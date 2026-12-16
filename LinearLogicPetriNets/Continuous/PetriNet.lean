import Mathlib.Basic.NNReal.Defs
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.SMulWithZero
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Order.Positive.Field

import LinearLogicPetriNets.Continuous.QuantaleDenotation

/-!
Continuous Petri nets induce continuous quantales.
-/

open NNReal

namespace PosReal
@[coe] def coe (r : PosReal) : ℝ≥0 := ⟨r, by grind⟩
instance : Coe PosReal ℝ≥0 where
  coe := coe
@[simp, grind =] lemma coe_one : coe 1 = 1 := rfl
@[simp, grind =] lemma coe_mul {r s} : coe (r * s) = coe r * coe s := rfl
end PosReal

abbrev RealMultiset (α : Type _) := α →₀ ℝ≥0

noncomputable instance {α} : SMul PosReal (RealMultiset α) where
  smul r x := (r : ℝ≥0) • x

lemma smul_posReal_eq_smul_nnReal {α} (r : PosReal) (x : RealMultiset α) : r • x = (r : ℝ≥0) • x :=
  rfl

attribute [local simp] smul_posReal_eq_smul_nnReal in
noncomputable instance {α} : DistribMulAction PosReal (RealMultiset α) where
  mul_smul := by simp [← SemigroupAction.mul_smul]
  one_smul := by simp
  smul_zero := by simp
  smul_add := by simp

structure ContPetriNet (P : Type _) (T : Type _) where
  pre : T → RealMultiset P
  post : T → RealMultiset P

variable {P T : Type*} (N : ContPetriNet P T)

namespace ContPetriNet

def Fires (M M' : RealMultiset P) (t : T) (r : ℝ≥0) :=
  ∃ M'', M = M'' + r • (N.pre t) ∧ M' = M'' + r • (N.post t)
def ReachableInOne M M' := ∃ t r, N.Fires M M' t r
abbrev Reachable := Relation.ReflTransGen N.ReachableInOne
@[simp] lemma reachable_refl M : N.Reachable M M := Relation.ReflTransGen.refl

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
@[grind ·]
lemma reachable_smul' {M M'} (s : PosReal) : N.Reachable M M' → N.Reachable (s • M) (s • M') := by
  apply reachable_smul
@[grind ·]
lemma reachable_smul_inv {M M'} (s : PosReal) :
    N.Reachable M (s • M') → N.Reachable (s⁻¹ • M) M' := by
  intro h
  apply N.reachable_smul' s⁻¹ at h
  rwa [inv_smul_smul] at h

abbrev DownwardsClosed (H : Set (RealMultiset P)) := ∀ M M', M ∈ H → N.Reachable M' M → M' ∈ H
def DownwardsClosedMarking := {H // N.DownwardsClosed H}
def DownwardsClosedMarking.downwardsClosure (H : Set (RealMultiset P)) :
    N.DownwardsClosedMarking :=
  ⟨{M' | ∃ M ∈ H, N.Reachable M' M}, by
    unfold DownwardsClosed
    intro M M' ⟨M'', hM'', hM⟩ reach
    use M''
    constructor
    · assumption
    · trans <;> assumption⟩
abbrev downSet := DownwardsClosedMarking.downwardsClosure N ∘ Singleton.singleton

namespace DownwardsClosedMarking

variable {N : ContPetriNet P T} (p q r : N.DownwardsClosedMarking)

def val := Subtype.val p
@[simp]
lemma mem_downwards_closure M H :
    M ∈ (DownwardsClosedMarking.downwardsClosure N H).val ↔ ∃ M' ∈ H, N.Reachable M M' := by
  simp [DownwardsClosedMarking.downwardsClosure, val]
@[ext] theorem ext (p q : N.DownwardsClosedMarking) (h : p.val = q.val) : p = q := Subtype.ext h
@[simp] lemma eq_downwards_closure : DownwardsClosedMarking.downwardsClosure N p.val = p := by
  ext M
  constructor
  · simp only [mem_downwards_closure, forall_exists_index, and_imp]
    intros
    apply p.prop <;> assumption
  · simp only [mem_downwards_closure]
    intro
    use M

def zero := downwardsClosure N {0}
def add := downwardsClosure N {Mp + Mq | (Mp ∈ p.val) (Mq ∈ q.val)}
@[simps]
instance : AddZero N.DownwardsClosedMarking where
  zero := zero
  add := add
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
  add_assoc p q r := by
    ext M'
    simp only [add_def, add, mem_downwards_closure, Set.mem_ofPred_eq,
      exists_exists_and_exists_and_eq_and]
    constructor
    · intro ⟨M'', ⟨Mp, ⟨hMp, Mq, hMq, reach_pq⟩⟩, Mr, hMr, reach_r⟩
      use Mp, hMp, Mq + Mr
      constructor
      · use Mq, hMq, Mr, hMr
      · rw [← add_assoc]
        trans
        · assumption
        · grind
    · intro ⟨Mp, hMp, M'', ⟨⟨Mq, hMq, Mr, hMr, reach_qr⟩, reach_p⟩⟩
      use Mp + Mq
      constructor
      · use Mp, hMp, Mq, hMq
      · use Mr, hMr
        trans
        · apply reach_p
        · rw [add_assoc]
          grind
  zero_add := zero_add
  add_zero := add_zero
  add_comm := add_comm
  nsmul := nsmulRec

variable (p q r : N.DownwardsClosedMarking)
def le := p.val ⊆ q.val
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
      simp only [le, val, Set.sUnion_subset_iff]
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
      simp only [le, val, Set.subset_sInter_iff]
      intro q hq
      rw [Set.mem_image val S] at hq
      rcases hq with ⟨q', hq', hq⟩
      rw [← hq]
      apply hp
      assumption
  top := ⟨Set.univ, by grind⟩
  le_top := by grind [le, val]
  bot := ⟨∅, by grind⟩
  bot_le := by grind [le, val]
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

def smul (s : PosReal) (p : N.DownwardsClosedMarking) := downwardsClosure N {s • Mp | Mp ∈ p.val}
@[simps]
instance : SMul PosReal N.DownwardsClosedMarking where
  smul := smul

theorem mul_smul (r s : PosReal) (p : N.DownwardsClosedMarking) : (r * s) • p = r • s • p := by
  ext M
  constructor
  · simp only [smul_def, smul, mem_downwards_closure, Set.mem_ofPred_eq, exists_exists_and_eq_and,
    forall_exists_index, and_imp]
    intro Mp Mp_mem_p M_reach_rsMp
    use s • Mp
    constructor
    · use Mp
    · simp_all [SemigroupAction.mul_smul]
  · simp only [smul_def, smul, mem_downwards_closure, Set.mem_ofPred_eq, exists_exists_and_eq_and,
    forall_exists_index, and_imp]
    intro M' Mp Mp_mem_p M'_reach_sMp M_reach_rMp
    use Mp, Mp_mem_p
    rw [SemigroupAction.mul_smul]
    trans
    · assumption
    · apply reachable_smul; assumption
theorem one_smul : (1 : PosReal) • p = p := by simp [smul]
theorem smul_zero (s : PosReal) : s • (0 : N.DownwardsClosedMarking) = 0 := by
  ext M
  constructor
  · simp only [zero_def, zero, smul_def, smul, mem_downwards_closure, Set.mem_singleton_iff,
    exists_eq_left, Set.mem_ofPred_eq, exists_exists_and_eq_and, forall_exists_index, and_imp]
    intro M0 M0_reach_0 M_reach_sM0
    trans
    · assumption
    · rw [← _root_.smul_zero s]
      apply reachable_smul; assumption
  · simp only [zero_def, zero, mem_downwards_closure, Set.mem_singleton_iff, exists_eq_left,
    smul_def, smul, Set.mem_ofPred_eq, exists_exists_and_eq_and]
    intro M_reach_0
    use s⁻¹ • M
    constructor
    · rw [← _root_.smul_zero s⁻¹]
      apply reachable_smul; assumption
    · simp
theorem smul_add (s : PosReal) (p q : N.DownwardsClosedMarking) : s • (p + q) = s • p + s • q := by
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
instance : DistribMulAction PosReal N.DownwardsClosedMarking where
  mul_smul := mul_smul
  one_smul := one_smul
  smul_zero := smul_zero
  smul_add := smul_add

@[simp, grind =]
lemma add_smul (r s : PosReal) (p : RealMultiset P) : (r + s) • p = r • p + s • p := by
  unfold HSMul.hSMul
  simp only [instHSMul]
  unfold SMul.smul
  unfold instSMulPosRealRealMultiset
  rw [← _root_.add_smul (r : ℝ≥0) (s : ℝ≥0)]
  rfl
instance : ContQuantale N.DownwardsClosedMarking where
  smul_sSup_distrib r s := by
    ext M
    simp [smul]
    grind
  add_le_smul r s p := by
    intro M
    simp only [smul_def, smul, mem_downwards_closure, Set.mem_ofPred_eq, exists_exists_and_eq_and,
      add_def, add, exists_exists_and_exists_and_eq_and, forall_exists_index, and_imp]
    intro Mp Mp_mem_p M_reach_r_add_s_smul_Mp
    use r • (r+s)⁻¹ • M
    constructor
    · use Mp
      constructor
      · assumption
      · grind
    · use s • (r+s)⁻¹ • M
      constructor
      · use Mp
        constructor
        · assumption
        · grind
      · simp [← add_smul]

end DownwardsClosedMarking

theorem denotation_soundness (AP : Type*) (Γ : List (LinearLogicCont.Formula AP))
    (A : LinearLogicCont.Formula AP) (m : AP → P) :
      Γ ⊢ A → Γ ⊨ A; (N.downSet ∘ (Finsupp.single · 1) ∘ m) :=
  ContQuantale.denotation_soundness

end ContPetriNet
