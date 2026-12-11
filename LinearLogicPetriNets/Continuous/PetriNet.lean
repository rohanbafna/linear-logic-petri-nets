import Mathlib.Basic.NNReal.Defs
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.SMulWithZero
import Mathlib.Algebra.Group.Finsupp

import LinearLogicPetriNets.Continuous.QuantaleDenotation

/-!
Continuous Petri nets induce continuous quantales.
-/

open NNReal

abbrev RealMultiset (α : Type _) := α →₀ ℝ≥0

structure ContPetriNet (P : Type _) (T : Type _) where
  pre : T → RealMultiset P
  post : T → RealMultiset P

variable {P T} (N : ContPetriNet P T)

namespace ContPetriNet

def Fires (M M' : RealMultiset P) (t : T) (r : ℝ≥0) :=
  ∃ M'', M = M'' + r • (N.pre t) ∧ M' = M'' + r • (N.post t)
def ReachableInOne M M' := ∃ t r, N.Fires M M' t r
abbrev Reachable := Relation.ReflTransGen N.ReachableInOne
@[simp] lemma reachable_refl M : N.Reachable M M := Relation.ReflTransGen.refl

abbrev downSet M := {M' | N.Reachable M' M}
abbrev downSetOfSet H := ⋃₀ (N.downSet '' H)

lemma fires_add {M M' t r} M'' :
    N.Fires M M' t r → N.Fires (M + M'') (M' + M'') t r := by
  intro ⟨M₁, fires_pre, fires_post⟩
  use M₁ + M''
  grind
lemma reachableInOne_add {M M'} M'' : N.ReachableInOne M M' → N.ReachableInOne (M + M'') (M' + M'')
  | ⟨t, r, fires⟩ => ⟨t, r, N.fires_add M'' fires⟩
@[grind ·]
lemma reachable_add_right {M M'} M'' : N.Reachable M M' → N.Reachable (M + M'') (M' + M'') := by
  intro h
  induction h <;> grind [reachableInOne_add]
@[grind ·]
lemma reachable_add_left {M M'} M'' : N.Reachable M M' → N.Reachable (M'' + M) (M'' + M') := by
  repeat rw [add_comm M'']
  apply reachable_add_right
lemma fires_smul {M M' t r} (s : ℝ≥0) :
    N.Fires M M' t r → N.Fires (s • M) (s • M') t (s * r) := by
  intro ⟨M₁, fires_pre, fires_post⟩
  use s • M₁
  simp [mul_smul, *]
lemma reachableInOne_smul {M M'} (s : ℝ≥0) :
    N.ReachableInOne M M' → N.ReachableInOne (s • M) (s • M')
  | ⟨t, r, fires⟩ => ⟨t, s * r, N.fires_smul s fires⟩
@[grind ·]
lemma reachable_smul {M M'} (s : ℝ≥0) : N.Reachable M M' → N.Reachable (s • M) (s • M') := by
  intro h
  induction h <;> grind [reachableInOne_smul]

abbrev DownwardsClosed (H : Set (RealMultiset P)) := ∀ M M', M ∈ H → N.Reachable M' M → M' ∈ H
def DownwardsClosedMarking := {H // N.DownwardsClosed H}
def DownwardsClosedMarking.downwards_closure (H : Set (RealMultiset P)) :
    N.DownwardsClosedMarking :=
  ⟨{M' | ∃ M ∈ H, N.Reachable M' M}, by
    unfold DownwardsClosed
    intro M M' ⟨M'', hM'', hM⟩ reach
    use M''
    constructor
    · assumption
    · trans <;> assumption⟩

namespace DownwardsClosedMarking

variable {N : ContPetriNet P T} (s t : ℝ≥0) (p q r : N.DownwardsClosedMarking)

def val := Subtype.val p
@[simp]
lemma mem_downwards_closure M H :
    M ∈ (downwards_closure N H).val ↔ ∃ M' ∈ H, N.Reachable M M' := by
  simp [downwards_closure, val]
@[ext] theorem ext (p q : N.DownwardsClosedMarking) (h : p.val = q.val) : p = q := Subtype.ext h
@[simp] lemma eq_downwards_closure : downwards_closure N p.val = p := by
  ext M
  constructor
  · simp only [mem_downwards_closure, forall_exists_index, and_imp]
    intros
    apply p.prop <;> assumption
  · simp only [mem_downwards_closure]
    intro
    use M

def zero := downwards_closure N {0}
def add := downwards_closure N {Mp + Mq | (Mp ∈ p.val) (Mq ∈ q.val)}
@[simps]
instance : AddZero N.DownwardsClosedMarking where
  zero := zero
  add := add
theorem add_assoc : (p + q) + r = p + (q + r) := by
  ext M'
  simp only [add_def, add, mem_downwards_closure, Set.mem_ofPred_eq,
    exists_exists_and_exists_and_eq_and]
  constructor
  · intro ⟨M'', ⟨Mp, ⟨hMp, Mq, hMq, reach_pq⟩⟩, Mr, hMr, reach_r⟩
    use Mp, hMp, Mq + Mr
    constructor
    · use Mq, hMq, Mr, hMr
    · rw [← _root_.add_assoc]
      trans
      · assumption
      · grind [reachable_add_right]
  · intro ⟨Mp, hMp, M'', ⟨⟨Mq, hMq, Mr, hMr, reach_qr⟩, reach_p⟩⟩
    use Mp + Mq
    constructor
    · use Mp, hMp, Mq, hMq
    · use Mr, hMr
      trans
      · apply reach_p
      · rw [_root_.add_assoc]
        grind [reachable_add_left]
theorem add_comm : p + q = q + p := by simp [add]; grind
theorem zero_add : 0 + p = p := by
  ext M
  simp only [zero_def, zero, add_def, add, mem_downwards_closure, Set.mem_singleton_iff,
    exists_eq_left, Set.mem_ofPred_eq, exists_exists_and_exists_and_eq_and]
  constructor
  · simp only [forall_exists_index, and_imp]
    intro M0 reach_zero Mp Mp_mem_p reach_Mp
    apply p.prop
    · assumption
    · trans
      · assumption
      · nth_rw 2 [← _root_.zero_add Mp]
        apply reachable_add_right
        assumption
  · intro M_mem_p
    use 0
    constructor
    · rfl
    · use M, M_mem_p
      simp [Relation.ReflTransGen.refl]
theorem add_zero : p + 0 = p := by rw [add_comm, zero_add]
instance : AddCommMonoid N.DownwardsClosedMarking where
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_comm := add_comm
  nsmul := nsmulRec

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

theorem add_sSup_distrib (x : N.DownwardsClosedMarking) (s : Set N.DownwardsClosedMarking) :
    x + sSup s = ⨆ y ∈ s, x + y := by
  ext M
  simp [add]
  grind
theorem sSup_add_distrib (s : Set N.DownwardsClosedMarking) (x : N.DownwardsClosedMarking) :
    sSup s + x = ⨆ y ∈ s, y + x := by grind [add_comm, add_sSup_distrib]
instance : IsAddQuantale N.DownwardsClosedMarking where
  add_sSup_distrib := add_sSup_distrib
  sSup_add_distrib := sSup_add_distrib

theorem downwards_closed_smul_of_ne_zero (h : s ≠ 0) : N.DownwardsClosed {s • Mp | Mp ∈ p.val} := by
  simp only [DownwardsClosed, Set.mem_ofPred_eq, forall_exists_index, and_imp]
  intro M M' Mp Mp_mem_p s_smul_Mp_eq_M M'_reach_M
  subst M
  use s⁻¹ • M'
  constructor
  · apply p.prop
    · assumption
    · apply N.reachable_smul s⁻¹ at M'_reach_M
      simp_all
  · simp [*]
def smul := downwards_closure N {s • Mp | Mp ∈ p.val}
@[simps]
instance : SMul ℝ≥0 N.DownwardsClosedMarking where
  smul := smul
-- The downwards_closure in the above statement is really only there for the case s = 0.
def smul_of_ne_zero (h : s ≠ 0) : N.DownwardsClosedMarking :=
  ⟨{s • Mp | Mp ∈ p.val}, downwards_closed_smul_of_ne_zero s p h⟩
theorem smul_eq_of_ne_zero (h : s ≠ 0) : s • p = smul_of_ne_zero s p h := by
  rw [← eq_downwards_closure (smul_of_ne_zero s p h)]
  simp [smul, smul_of_ne_zero]
  rfl

theorem mul_smul (r s : ℝ≥0) (p : N.DownwardsClosedMarking) : (r * s) • p = r • s • p := by
  ext M
  constructor
  · simp only [smul_def, smul, mem_downwards_closure, Set.mem_ofPred_eq, exists_exists_and_eq_and,
    forall_exists_index, and_imp]
    intro Mp Mp_mem_p M_reach_rsMp
    use s • Mp
    constructor
    · use Mp
    · simp [← SemigroupAction.mul_smul, *]
  · simp only [smul_def, smul, mem_downwards_closure, Set.mem_ofPred_eq, exists_exists_and_eq_and,
    forall_exists_index, and_imp]
    intro M' Mp Mp_mem_p M'_reach_sMp M_reach_rMp
    use Mp, Mp_mem_p
    rw [SemigroupAction.mul_smul]
    trans
    · assumption
    · grind
theorem one_smul : (1 : ℝ≥0) • p = p := by
  simp [smul]
theorem smul_zero : s • (0 : N.DownwardsClosedMarking) = 0 := by
  ext M
  constructor
  · simp only [zero_def, zero, smul_def, smul, mem_downwards_closure, Set.mem_singleton_iff,
    exists_eq_left, Set.mem_ofPred_eq, exists_exists_and_eq_and, forall_exists_index, and_imp]
    intro M0 M0_reach_0 M_reach_sM0
    trans
    · assumption
    · rw [← _root_.smul_zero s]
      grind
  · simp only [zero_def, zero, mem_downwards_closure, Set.mem_singleton_iff, exists_eq_left,
    smul_def, smul, Set.mem_ofPred_eq, exists_exists_and_eq_and]
    intro M_reach_0
    use s⁻¹ • M
    constructor
    · rw [← _root_.smul_zero s⁻¹]
      grind
    · by_cases s = 0 <;> simp [*]
theorem smul_add : s • (p + q) = s • p + s • q := by
  ext M
  simp only [add_def, add, smul_def, smul, mem_downwards_closure, Set.mem_ofPred_eq,
    exists_exists_and_exists_and_eq_and, exists_exists_and_eq_and]
  constructor <;> simp only [forall_exists_index, and_imp]
  · intro M' Mp Mp_mem_p Mq Mq_mem_q M'_reach_Mp_add_Mq M_reach_sM'
    use s • Mp
    constructor
    · use Mp
    · use s • Mq
      constructor
      · use Mq
      · rw [← _root_.smul_add]
        trans
        · assumption
        · grind
  · intro Mp' Mp Mp_mem_p Mp'_reach_sMp Mq' Mq Mq_mem_q Mq'_reach_sMq M_reach_Mp'_add_Mq'
    use Mp + Mq
    constructor
    · use Mp, Mp_mem_p, Mq
    · trans
      · assumption
      · rw [_root_.smul_add]
        trans
        · apply reachable_add_right
          assumption
        · grind
theorem zero_smul : (0 : ℝ≥0) • p = 0 := by
  simp [smul, zero]
  sorry
theorem add_smul : (s + t) • p = s • p + t • p := by
  by_cases hs : s = 0
  · subst s
    rw [_root_.zero_add, zero_smul, zero_add]
  · by_cases ht : t = 0
    · subst t
      rw [_root_.add_zero, zero_smul, add_zero]
    · have : s + t ≠ 0 := by simp [*]
      rw [smul_eq_of_ne_zero (h := this), smul_eq_of_ne_zero (h := hs),
      smul_eq_of_ne_zero (h := ht)]
      simp [smul_of_ne_zero]
      sorry
  done
  -- ext M
  -- simp [add, smul]
  -- constructor <;> simp only [forall_exists_index, and_imp]
  -- · intro Mp Mp_mem_p M_reach_s_add_t_smul_Mp
  --   use s • Mp
  --   constructor
  --   · use Mp
  --   · use t • Mp
  --     constructor
  --     · use Mp
  --     · rw [_root_.add_smul] at M_reach_s_add_t_smul_Mp
  --       assumption
  -- · intro sMp Mp Mp_mem_p sMp_reach_sMp tMp' Mp' Mp'_mem_p tMp'_reach_tMp' M_reach_sMp_add_tMp'
  --   use Mp + Mp'
  --   constructor
  --   ·
  --   · trans
  --     · assumption
  --     · rw [_root_.add_smul]

instance : Module ℝ≥0 N.DownwardsClosedMarking where
  mul_smul := mul_smul
  one_smul := one_smul
  smul_zero := smul_zero
  smul_add := smul_add
  add_smul := add_smul
  zero_smul := zero_smul

theorem smul_sSup_distrib (r : ℝ≥0) (s : Set N.DownwardsClosedMarking) :
    r • sSup s = ⨆ y ∈ s, r • y := by
  ext M
  simp [smul]
  grind
instance : IsContQuantale N.DownwardsClosedMarking where
  smul_sSup_distrib := smul_sSup_distrib

end DownwardsClosedMarking
end ContPetriNet
