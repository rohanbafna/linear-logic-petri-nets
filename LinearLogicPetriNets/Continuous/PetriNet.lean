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
@[simp, grind =] lemma coe_add {r s} : coe (r + s) = coe r + coe s := rfl
@[simp, grind =] lemma coe_one : coe 1 = 1 := rfl
@[simp, grind =] lemma coe_mul {r s} : coe (r * s) = coe r * coe s := rfl
@[simp, grind =] lemma coe_inv {r} : coe (r⁻¹) = (coe r)⁻¹ := rfl

@[simp, grind .] lemma coe_pos {r} : coe r ≠ 0 := by rw [← pos_iff_ne_zero]; exact r.2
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
@[grind ·]
lemma reachable_add {M1 M2 M1' M2'} :
    N.Reachable M1 M2 → N.Reachable M1' M2' → N.Reachable (M1 + M1') (M2 + M2') := by
  intro h1 h2
  trans
  · apply reachable_add_left
    assumption
  · apply reachable_add_right
    assumption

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
lemma mem_val M : M ∈ p.val ↔ ∃ M' ∈ p.val, N.Reachable M M' := by
  constructor
  · intro M_mem_p
    use M
  · intro ⟨M', M'_mem_p, M'_reach_M⟩
    exact p.property M' M M'_mem_p M'_reach_M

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
instance : AddZero N.DownwardsClosedMarking where
  zero := zero
  add := add
@[simp, grind =]
lemma val_zero : (0 : N.DownwardsClosedMarking).val = {M | N.Reachable M 0} := by
  simp [val, OfNat.ofNat, Zero.zero, zero, downwardsClosure]
@[simp, grind =]
lemma val_add : (p + q).val = {M | ∃ Mp ∈ p.val, ∃ Mq ∈ q.val, N.Reachable M (Mp + Mq)} := by
  simp [(· + ·), Add.add, add, downwardsClosure]
  rfl
theorem add_comm : p + q = q + p := by ext; simp; grind
theorem zero_add : 0 + p = p := by
  ext M
  simp only [val_add, val_zero, Set.mem_ofPred_eq]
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
    simp only [val_add, Set.mem_ofPred_eq]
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
@[simp] lemma val_sup (p q : N.DownwardsClosedMarking) : (p ⊔ q).val = p.val ∪ q.val := rfl
@[simp] lemma val_inf (p q : N.DownwardsClosedMarking) : (p ⊓ q).val = p.val ∩ q.val := rfl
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
  simp
  grind
theorem sSup_add_distrib (s : Set N.DownwardsClosedMarking) (x : N.DownwardsClosedMarking) :
    sSup s + x = ⨆ y ∈ s, y + x := by grind [add_comm, add_sSup_distrib]
instance : IsAddQuantale N.DownwardsClosedMarking where
  add_sSup_distrib := add_sSup_distrib
  sSup_add_distrib := sSup_add_distrib

def smul (s : PosReal) (p : N.DownwardsClosedMarking) : N.DownwardsClosedMarking :=
  ⟨{s • Mp | Mp ∈ p.val}, by
    intro M M' ⟨Mp, Mp_mem_p, sMp_eq_M⟩ M'_reach_M
    subst M
    apply reachable_smul_inv at M'_reach_M
    use s⁻¹ • M'
    constructor
    · grind [mem_val]
    · simp⟩
instance : SMul PosReal N.DownwardsClosedMarking where
  smul := smul
@[simp]
lemma val_smul (s : PosReal) : (s • p).val = {s • Mp | Mp ∈ p.val} := rfl

theorem mul_smul (r s : PosReal) (p : N.DownwardsClosedMarking) : (r * s) • p = r • s • p := by
  ext M
  constructor <;>
    simp only [val_smul, Set.mem_ofPred_eq, exists_exists_and_eq_and, forall_exists_index, and_imp]
  · intro Mp Mp_mem_p M_reach_rsMp
    use Mp
    constructor
    · assumption
    · simp_all [SemigroupAction.mul_smul]
  · intro M' Mp r_smul_s_smul_M'_eq_M
    use M'
    simp [*, SemigroupAction.mul_smul]
theorem one_smul : (1 : PosReal) • p = p := by ext; simp
theorem smul_zero (s : PosReal) : s • (0 : N.DownwardsClosedMarking) = 0 := by
  ext M
  constructor <;> simp only [val_smul, val_zero, Set.mem_ofPred_eq, forall_exists_index, and_imp]
  · intro M0 M0_reach_0 M_reach_sM0
    subst M
    rw [← inv_inv s]
    apply reachable_smul_inv
    simp [*]
  · intro M_reach_0
    use s⁻¹ • M
    constructor
    · rw [← _root_.smul_zero s⁻¹]
      apply reachable_smul; assumption
    · simp
theorem smul_add (s : PosReal) (p q : N.DownwardsClosedMarking) : s • (p + q) = s • p + s • q := by
  ext M
  constructor <;> simp only [val_smul, val_add, Set.mem_ofPred_eq, exists_exists_and_eq_and,
    forall_exists_index, and_imp]
  · intro M' Mp Mp_mem_p Mq Mq_mem_q M'_reach_Mp_add_Mq M_reach_sM'
    subst M
    use Mp
    constructor
    · assumption
    · use Mq
      constructor
      · assumption
      · rw [← _root_.smul_add]
        grind
  · intro Mp Mp_mem_p Mq Mq_mem_q M_reach_sMp_add_sMq
    use s⁻¹ • M
    constructor
    · use Mp, Mp_mem_p, Mq, Mq_mem_q
      grind [_root_.smul_add]
    · simp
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
    simp
    grind
  add_le_smul r s p := by
    intro M
    simp only [val_smul, add_smul, Set.mem_ofPred_eq, val_add, exists_exists_and_eq_and,
      forall_exists_index, and_imp]
    intro Mp Mp_mem_p M_reach_r_add_s_smul_Mp
    subst M
    use Mp, Mp_mem_p, Mp, Mp_mem_p

end DownwardsClosedMarking

noncomputable abbrev ofFormula {AP : Type*} (m : AP → P) := N.downSet ∘ (Finsupp.single · 1) ∘ m

theorem denotation_soundness (AP : Type*) (Γ : List (LinearLogicCont.Formula AP))
    (A : LinearLogicCont.Formula AP) (m : AP → P) :
      Γ ⊢ A → Γ ⊨ A; N.ofFormula m :=
ContQuantale.denotation_soundness

theorem split_converse_fails : ∃ (AP : Type) (r s : PosReal) (A : LinearLogicCont.Formula AP),
    IsEmpty ([r • A, s • A] ⊢ ((r + s) • A)) := by
  use Bool, 1, 1, true + false
  constructor
  intro e
  let N : ContPetriNet Bool Empty := ⟨Empty.elim, Empty.elim⟩
  apply denotation_soundness (N := N) (m := id) at e
  have : N.Reachable = Eq := by
    ext M M'
    constructor
    · intro h; induction h
      · rfl
      · simp [ReachableInOne] at *
    · intro h; subst M'; rfl
  suffices
    Finsupp.single true (1 : ℝ≥0) = Finsupp.single false 1 ∨
      Finsupp.single false (1 : ℝ≥0) = Finsupp.single true 1
    by
      rcases this with e | e <;> apply congrArg (· true) at e <;> grind
  simp_all [Models.models, ContQuantale.entails, LE.le, DownwardsClosedMarking.le, Set.ofPred_or,
  Set.Subset]

end ContPetriNet
