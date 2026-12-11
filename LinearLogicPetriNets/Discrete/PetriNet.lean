import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.AddSub
import Mathlib.Order.SetNotation
import Mathlib.Algebra.Order.Quantale
import Mathlib.Data.Set.Lattice.Bounded

import LinearLogicPetriNets.Discrete.QuantaleDenotation

/-! Petri nets, and the quantale structure on downwards-closed sets of multisets. -/

structure PetriNet (P : Type _) (T : Type _) where
  pre : T → Multiset P
  post : T → Multiset P

variable {P T} (N : PetriNet P T)

namespace PetriNet

def Fires (M M' : Multiset P) (t : T) := ∃ M'', M = M'' + N.pre t ∧ M' = M'' + N.post t
def ReachableInOne (M M' : Multiset P) := ∃ t, N.Fires M M' t
abbrev Reachable := Relation.ReflTransGen N.ReachableInOne

lemma fires_add {M M' : Multiset P} {t : T} M'' :
    N.Fires M M' t → N.Fires (M + M'') (M' + M'') t := by
  intro ⟨M₁, fires_pre, fires_post⟩
  use M₁ + M''
  constructor
  · rw [fires_pre, Multiset.add_assoc, Multiset.add_comm (N.pre t), Multiset.add_assoc]
  · rw [fires_post, Multiset.add_assoc, Multiset.add_comm (N.post t), Multiset.add_assoc]

lemma reachableInOne_add {M M' : Multiset P} M'' :
    N.ReachableInOne M M' → N.ReachableInOne (M + M'') (M' + M'')
  | ⟨t, fires⟩ => ⟨t, N.fires_add M'' fires⟩

lemma reachable_add_right (M M' M'' : Multiset P) :
    N.Reachable M M' → N.Reachable (M + M'') (M' + M'') := by
  intro h
  induction h with
  | refl => rfl
  | tail r r₁ rp =>
    grw [rp]
    apply Relation.ReflTransGen.single
    apply reachableInOne_add
    assumption

lemma reachable_add_left (M M' M'' : Multiset P) :
    N.Reachable M M' → N.Reachable (M'' + M) (M'' + M') := by
  repeat rw [Multiset.add_comm M'']
  apply reachable_add_right

abbrev DownwardsClosed (H : Set (Multiset P)) := ∀ M M', M ∈ H → N.Reachable M' M → M' ∈ H
def DownwardsClosedMarking := {H // N.DownwardsClosed H}
def DownwardsClosedMarking.downwards_closure (H : Set (Multiset P)) : N.DownwardsClosedMarking :=
  ⟨{M' | ∃ M ∈ H, N.Reachable M' M}, by
    unfold DownwardsClosed
    intro M M' ⟨M'', hM'', hM⟩ reach
    use M''
    constructor
    · assumption
    · trans <;> assumption⟩

namespace DownwardsClosedMarking

variable {N : PetriNet P T} (p q r : N.DownwardsClosedMarking)

def val := Subtype.val p

@[ext] theorem ext (p q : N.DownwardsClosedMarking) (h : p.val = q.val) : p = q := Subtype.ext h
def one := downwards_closure N {0}
def mul := downwards_closure N {Mp + Mq | (Mp ∈ p.val) (Mq ∈ q.val)}
instance : MulOne N.DownwardsClosedMarking where
  one := one
  mul := mul
theorem mul_assoc : (p * q) * r = p * (q * r) := by
  rcases p with ⟨p, hp⟩
  rcases q with ⟨q, hq⟩
  rcases r with ⟨r, hr⟩
  simp only [DownwardsClosedMarking, HMul.hMul, Mul.mul, mul, downwards_closure,
    Set.mem_ofPred_eq, exists_exists_and_exists_and_eq_and, Subtype.mk.injEq]
  ext M'
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro ⟨M'', ⟨Mp, ⟨hMp, Mq, hMq, reach_pq⟩⟩, Mr, hMr, reach_r⟩
    use Mp, hMp, Mq + Mr
    constructor
    · use Mq, hMq, Mr, hMr
    · trans
      · apply reach_r
      · rw [← Multiset.add_assoc]
        apply reachable_add_right
        assumption
  · intro ⟨Mp, hMp, M'', ⟨⟨Mq, hMq, Mr, hMr, reach_qr⟩, reach_p⟩⟩
    use Mp + Mq
    constructor
    · use Mp, hMp, Mq, hMq
    · use Mr, hMr
      trans
      · apply reach_p
      · rw [Multiset.add_assoc]
        apply reachable_add_left
        assumption
theorem mul_comm : p * q = q * p := by
  simp only [HMul.hMul, Mul.mul, mul]
  repeat apply congrArg
  ext x
  constructor <;> (intro ⟨a, ha, b, hb, hx⟩; use b, hb, a, ha; simp [Multiset.add_comm, *])
theorem one_mul : 1 * p = p := by
  apply Subtype.ext
  ext M
  constructor
  · simp only [HMul.hMul, Mul.mul, mul, downwards_closure, OfNat.ofNat, One.one, one,
    Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq, exists_exists_and_exists_and_eq_and,
    forall_exists_index, and_imp]
    intro M' reach_zero M'' M''_mem_p reach_M''
    apply p.prop
    · assumption
    · trans
      · assumption
      · nth_rw 2 [← Multiset.zero_add M'']
        apply reachable_add_right
        assumption
  · simp only [HMul.hMul, Mul.mul, mul, downwards_closure, Set.mem_ofPred_eq,
    exists_exists_and_exists_and_eq_and]
    intro M_mem_p
    use 0
    constructor
    · simp [OfNat.ofNat, One.one, one, downwards_closure, val]
      rfl
    · use M, M_mem_p
      simp [Relation.ReflTransGen.refl]
theorem mul_one : p * 1 = p := by rw [mul_comm, one_mul]
instance : CommMonoid N.DownwardsClosedMarking where
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  mul_comm := mul_comm

variable (p q r : N.DownwardsClosedMarking)
def le := p.1 ⊆ q.1
instance : LE N.DownwardsClosedMarking where
  le := le
theorem le_refl : le p p := by apply Set.Subset.refl
theorem le_trans : le p q → le q r → le p r := by grind [le]
theorem le_antisymm : p ≤ q → q ≤ p → p = q := by simp only [LE.le]; intros; ext; grind [val, le]

instance : CompleteLattice N.DownwardsClosedMarking where
  le := le
  le_refl := le_refl
  le_trans := le_trans
  le_antisymm := le_antisymm
  sup p q := ⟨p.val ∪ q.val, by
    rcases p with ⟨p, hp⟩
    rcases q with ⟨q, hq⟩
    rintro M M' (M_mem_p | M_mem_q) reach
    · left
      apply hp <;> assumption
    · right
      apply hq <;> assumption⟩
  le_sup_left := by grind [val, le]
  le_sup_right := by grind [val, le]
  sup_le := by grind [val, le]
  inf p q := ⟨p.val ∩ q.val, by
    rcases p with ⟨p, hp⟩
    rcases q with ⟨q, hq⟩
    rintro M M' ⟨M_mem_p, M_mem_q⟩ reach
    constructor <;> apply_assumption <;> assumption⟩
  inf_le_left := by grind [val, le]
  inf_le_right := by grind [val, le]
  le_inf := by grind [val, le]
  sSup S := ⟨⋃₀ (val '' S), by
    intro M M' M_mem_sSup reach
    simp only [Set.mem_sUnion] at M_mem_sSup
    rcases M_mem_sSup with ⟨p, p_mem_S, M_mem_p⟩
    use p, p_mem_S
    rw [Set.mem_image val S] at p_mem_S
    rcases p_mem_S with ⟨p', hp', hp⟩
    subst p
    apply p'.prop <;> assumption⟩
  isLUB_sSup := by
    intro S
    constructor
    · intro p p_mem_S
      apply Set.subset_sUnion_of_mem
      apply Set.mem_image_of_mem
      assumption
    · intro p hp
      simp only [le, Set.sUnion_subset_iff]
      intro q hq
      rw [Set.mem_image val S] at hq
      rcases hq with ⟨q', hq', hq⟩
      rw [← hq]
      apply hp
      assumption
  sInf S := ⟨⋂₀ (val '' S), by
    intro M M' M_mem_sInf reach H H_mem_S
    simp only [Set.mem_sInter] at M_mem_sInf
    rw [Set.mem_image val S] at H_mem_S
    rcases H_mem_S with ⟨H, H_mem_S, H_eq⟩
    subst H_eq
    apply H.prop
    · apply M_mem_sInf
      apply Set.mem_image_of_mem
      assumption
    · assumption⟩
  isGLB_sInf := by
    intro S
    constructor
    · intro p p_mem_S
      apply Set.sInter_subset_of_mem
      apply Set.mem_image_of_mem
      assumption
    · intro p hp
      simp only [le, Set.subset_sInter_iff]
      intro q hq
      rw [Set.mem_image val S] at hq
      rcases hq with ⟨q', hq', hq⟩
      rw [← hq]
      apply hp
      assumption
  top := ⟨Set.univ, by grind⟩
  le_top := by grind [le]
  bot := ⟨∅, by grind⟩
  bot_le := by grind [le]

@[simp]
lemma mem_sSup x (s : Set N.DownwardsClosedMarking) : x ∈ (sSup s).val ↔ ∃ H ∈ s, x ∈ H.val := by
  simp [val, sSup]
@[simp]
lemma mem_iSup x (f : N.DownwardsClosedMarking → N.DownwardsClosedMarking)
    (s : Set N.DownwardsClosedMarking) :
    x ∈ (⨆ y ∈ s, f y).val ↔ ∃ y ∈ s, x ∈ (f y).val := by
  simp [iSup]
@[simp]
lemma mem_downwards_closure M H :
    M ∈ (downwards_closure N H).val ↔ ∃ M' ∈ H, N.Reachable M M' := by
  simp [downwards_closure, val]

theorem mul_sSup_distrib (x : N.DownwardsClosedMarking) (s : Set N.DownwardsClosedMarking) :
    x * sSup s = ⨆ y ∈ s, x * y := by
  ext M
  simp [HMul.hMul, Mul.mul, mul]
  grind

theorem sSup_mul_distrib (s : Set N.DownwardsClosedMarking) (x : N.DownwardsClosedMarking) :
    sSup s * x = ⨆ y ∈ s, y * x := by simp [mul_comm, mul_sSup_distrib]

instance : IsQuantale N.DownwardsClosedMarking where
  mul_sSup_distrib := mul_sSup_distrib
  sSup_mul_distrib := sSup_mul_distrib

end PetriNet.DownwardsClosedMarking

namespace PetriNet
def valuation {A} (_ : PetriNet P T) (v : A → P) (x : A) : N.DownwardsClosedMarking :=
  DownwardsClosedMarking.downwards_closure N {{v x}}

end PetriNet
