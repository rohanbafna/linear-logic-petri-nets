import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.GroupWithZero.Action.Defs
import LinearLogicPetriNets.Continuous.LinearLogic
import LinearLogicPetriNets.DenotationNotation

/-!
Continuous linear logic is modeled by an analog of quantales, which we call continuous quantales.
Continuous quantales are quantales that are ℝ≥0 semimodules respecting the order.
-/

/-- A continuous quantale is a quantale that is also a ℝ≥0-semimodule, where scalar multiplication
  distributes over supremum. -/
class ContQuantale (α : Type*) [AddCommMonoid α] [CompleteLattice α] [DistribMulAction PosReal α]
    [IsAddQuantale α] where
  add_le_smul (r s : PosReal) (x : α) : (r + s) • x ≤ r • x + s • x
  smul_sSup_distrib (r : PosReal) (s : Set α) : r • sSup s = ⨆ y ∈ s, r • y

attribute [grind .] ContQuantale.add_le_smul

variable? {α : Type*} [ContQuantale α] => {α : Type*} [AddCommMonoid α] [CompleteLattice α]
  [DistribMulAction PosReal α] [IsAddQuantale α] [ContQuantale α]

namespace ContQuantale

@[gcongr]
theorem smul_mono (r : PosReal) : Monotone (fun (x : α) => r • x) := by
  intro x y h
  rw [← right_eq_sup] at *
  nth_rw 1 [h]
  simp only
  have : x ⊔ y = sSup {x, y} := by simp
  rw [this, smul_sSup_distrib, iSup_insert, iSup_singleton]

@[simp]
theorem smul_sup_distrib (r : PosReal) (x y : α) : r • (x ⊔ y) = r • x ⊔ r • y := by
  rw [← sSup_pair, smul_sSup_distrib, iSup_pair]

variable {AP : Type*} (m : AP → α)

open LinearLogicCont

/-!
The denotation of a continuous linear logic formula as elements of a continuous quantale, induced by
an assignment of atomic propositions to elements of the quantale.
-/
def linear_denotation (m : AP → α) : Formula AP → α
| (atom : AP) => m atom
| .scale r a => r • linear_denotation m a
| a ⊗ b => linear_denotation m a + linear_denotation m b
| 1 => 0
| a & b => linear_denotation m a ⊓ linear_denotation m b
| 𝕋 => ⊤
| .plus a b => linear_denotation m a ⊔ linear_denotation m b
| 𝔽 => ⊥
| a ⊸ b => sSup {c : α | c + (linear_denotation m a) ≤ (linear_denotation m b)}
instance : Denotation AP (Formula AP) α := ⟨linear_denotation⟩

section
omit [IsAddQuantale α] [ContQuantale α]
@[simp, grind =]
lemma denotation_atom (x : AP) : ⟦ Formula.atom x; m ⟧ = m x := rfl
@[simp, grind =]
lemma denotation_scale (r : PosReal) (a : Formula AP) : ⟦ r • a; m ⟧ = r • ⟦ a; m ⟧ := rfl
@[simp, grind =]
lemma denotation_tensor (a b : Formula AP) : ⟦ a ⊗ b; m ⟧ = ⟦ a; m ⟧ + ⟦ b; m ⟧ := rfl
@[simp, grind =]
lemma denotation_one : ⟦ (1 : Formula AP); m ⟧ = 0 := rfl
@[simp, grind =]
lemma denotation_with (a b : Formula AP) : ⟦ a & b; m ⟧ = ⟦ a; m ⟧ ⊓ ⟦ b; m ⟧ := rfl
@[simp, grind =]
lemma denotation_true : ⟦ (𝕋 : Formula AP); m ⟧ = ⊤ := rfl
@[simp, grind =]
lemma denotation_plus (a b : Formula AP) : ⟦ a + b; m ⟧ = ⟦ a; m ⟧ ⊔ ⟦ b; m ⟧ := rfl
@[simp, grind =]
lemma denotation_false : ⟦ (𝔽 : Formula AP); m ⟧ = ⊥ := rfl
end
omit [ContQuantale α] in
@[simp, grind =]
lemma denotation_implies (a b : Formula AP) x :
    x ≤ ⟦ a ⊸ b; m ⟧ ↔ x + ⟦ a; m ⟧ ≤ ⟦ b; m ⟧ := by
  constructor
  · intro h; grw [h]; simp [Denotation.denotation, linear_denotation, sSup_add_distrib]
  · intro h
    simp only [Denotation.denotation, linear_denotation] at *
    apply le_sSup
    simp [h]

/-!
The denotation of a real-valued multiset of linear logic formulas is the sum of the denotations of
each formula, each scaled by their multiplicity.
-/
def linear_denotation_list : List (Formula AP) → α :=
  List.sum ∘ List.map (linear_denotation m)
instance : Denotation AP (List (Formula AP)) α := ⟨linear_denotation_list⟩
section
omit [IsAddQuantale α] [ContQuantale α]
attribute [local simp] Denotation.denotation linear_denotation_list
@[simp, grind =]
lemma denotation_empty : ⟦ ([] : List (Formula AP)); m ⟧ = 0 := by simp
@[simp, grind =]
lemma denotation_cons (A : Formula AP) (Γ : List (Formula AP)) :
    ⟦ A :: Γ; m ⟧ = ⟦ A; m ⟧ + ⟦ Γ; m ⟧ := by
  simp
@[simp, grind =]
lemma denotation_append (Γ Δ : List (Formula AP)) : ⟦ Γ ++ Δ; m ⟧ = ⟦ Γ; m ⟧ + ⟦ Δ; m ⟧ := by simp
@[simp, grind =]
lemma denotation_scale_list (r : PosReal) (Γ : List (Formula AP)) :
    ⟦ r • Γ; m ⟧ = r • ⟦ Γ; m ⟧ := by
  have : ∀ (m : AP → α) r a, linear_denotation m (r • a) = r • linear_denotation m a :=
    denotation_scale
  induction Γ <;> simp_all
end

/-!
Semantic entailment Γ ⊨ a, like for the discrete case, means that ⟦ Γ ⟧ ≤ ⟦ a ⟧.
-/
def entails (m : AP → α) (Γ : List (Formula AP)) (a : Formula AP) : Prop :=
  ⟦ Γ; m ⟧ ≤ ⟦ a; m ⟧
instance : Models (AP → α) (List (Formula AP)) (Formula AP) := ⟨entails⟩

/-!
The denotation of continuous linear logic formulas as elements of continuous quantales is sound.
-/
theorem denotation_soundness {Γ} {a : Formula AP} {m : AP → α} : Γ ⊢ a → Γ ⊨ a; m := by
  simp only [Models.models, entails]
  intro h
  induction h with
  | id => simp
  | scale_scale_entails_scale => grind [smul_smul]
  | scale_distrib_plus => simp
  | scale_distrib_tensor => simp
  | exchange => grind
  | cut _ _ h₁ h₂ ih₁ ih₂ => grw [← ih₂, denotation_append, ih₁]; simp
  | @entails_scale Γ _ r _ ih =>
    apply smul_mono r at ih
    simp only [denotation_scale_list, denotation_scale] at *
    grw [← ih]
    simp
  | scale_one_entails => simp_all
  | scale_split _ _ _ ih => grw [← ih]; simp; grind [add_assoc, add_le_add_left, add_comm]
  | entails_tensor _ h₁ h₂ ih₁ ih₂ =>
    simp only [denotation_append, denotation_tensor]; grw [ih₁, ih₂]
  | tensor_entails h ih => grw [← ih]; simp [add_assoc]
  | entails_one => simp
  | one_entails => simp [*]
  | entails_with => simp [*]
  | with_entailsₗ _ ih =>
    grw [← ih]
    simp only [denotation_cons, denotation_with]
    apply add_left_mono
    simp
  | with_entailsᵣ _ ih =>
    grw [← ih]
    simp only [denotation_cons, denotation_with]
    apply add_left_mono
    simp
  | entails_true => simp
  | entails_plusₗ _ _ ih => grw [ih]; simp
  | entails_plusᵣ _ _ ih => grw [ih]; simp
  | plus_entails => simp_all [AddQuantale.sup_add_distrib]
  | false_entails => simp
  | entails_implies _ ih => simp_all [add_comm]
  | @implies_entails _ _ a b _  _ _ ih₁ ih₂ =>
    grw [← ih₂]
    simp only [List.cons_append, denotation_cons, denotation_append]
    have := le_refl ⟦a ⊸ b; m⟧
    rw [denotation_implies] at this
    grw [ih₁, ← this, add_assoc]

def CompleteQuantale (AP : Type*) := {I : Set (Formula AP) //
  (∀ A, ∀ B ∈ I, Nonempty ([A] ⊢ B) → A ∈ I) ∧
  ∀ X : List (Formula AP), (∀ A ∈ X, A ∈ I) → X.sum ∈ I}
def CompleteQuantale.ofFormula (A : Formula AP) : CompleteQuantale AP :=
  ⟨{B : Formula AP | Nonempty ([B] ⊢ A)}, by
    constructor
    · intro B C ⟨C_entails_A⟩ ⟨B_entails_C⟩
      constructor
      apply entails.cut [B] <;> assumption
    · intro X X_subset_me
      induction X
      · constructor; constructor
      · rw [List.sum_cons]
        constructor
        constructor <;> (apply Classical.choice; simp_all)⟩

@[simp] theorem false_mem (p : CompleteQuantale AP) : 𝔽 ∈ p.1 := p.2.2 [] (by grind)
@[simp] theorem plus_mem {p : CompleteQuantale AP} {A B : Formula AP}
    (hA : A ∈ p.1) (hB : B ∈ p.1) :
    A + B ∈ p.1 := by
  apply p.2.1
  · exact p.2.2 [A, B] (by grind)
  · constructor
    apply entails.plus_entails
    · apply entails.entails_plusₗ; constructor
    · apply entails.entails_plusᵣ; apply entails.entails_plusₗ; constructor

instance (AP) : AddZero (CompleteQuantale AP) where
  zero := .ofFormula 𝔽
  add p q := ⟨{ A : Formula AP | ∃ B ∈ p.1, ∃ C ∈ q.1, Nonempty ([A] ⊢ B ⊗ C) },
    by
      constructor
      · intro A B ⟨C, hC, D, hD, ⟨hB⟩⟩ ⟨A_entails_B⟩
        use C, hC, D, hD
        constructor
        apply entails.cut [_] <;> assumption
      · intro X hX
        induction X with
        | nil => use 𝔽, false_mem p, 𝔽, false_mem q; constructor; constructor
        | cons A X ih =>
          simp_all only [List.mem_cons, or_true, implies_true, Set.mem_ofPred_eq, forall_const,
            forall_eq_or_imp, List.sum_cons]
          rcases ih with ⟨BX, BX_mem_p, CX, CX_mem_q, ⟨ih⟩⟩
          rcases hX with ⟨⟨BA, BA_mem_p, CA, CA_mem_q, ⟨hX⟩⟩, hA⟩
          use BA + BX, plus_mem BA_mem_p BX_mem_p,  CA + CX, plus_mem CA_mem_q CX_mem_q
          constructor; constructor
          · apply entails.cut [_]
            · assumption
            · constructor; apply entails.entails_tensor [_] <;>
                (apply entails.entails_plusₗ; apply entails.id)
          · apply entails.cut [_]
            · assumption
            · constructor; apply entails.entails_tensor [_] <;>
                (apply entails.entails_plusᵣ; apply entails.id)⟩

instance (AP) : AddCommMagma (CompleteQuantale AP) where
  add_comm p q := by
    simp [(· + ·), Add.add]
    sorry

instance (AP) : AddCommMonoid (CompleteQuantale AP) :=
  let zero_add := sorry
  {
    add_assoc := sorry
    zero_add := zero_add
    add_zero := by intros; rw [add_comm, zero_add]
    nsmul := nsmulRec
  }

instance (AP) : CompleteLattice (CompleteQuantale AP) where
  le p q := p.1 ≤ q.1
  le_refl := sorry
  le_trans := sorry
  le_antisymm := sorry
  sup := sorry
  le_sup_left := sorry
  le_sup_right := sorry
  sup_le := sorry
  inf := sorry
  inf_le_left := sorry
  inf_le_right := sorry
  le_inf := sorry
  sSup S := ⟨Set.sUnion (Subtype.val '' S), sorry⟩
  isLUB_sSup := sorry
  sInf := sorry
  isGLB_sInf := sorry
  top := sorry
  le_top := sorry
  bot := sorry
  bot_le := sorry

instance (AP) : DistribMulAction PosReal (CompleteQuantale AP) where
  smul s p := ⟨{ A : Formula AP | ∃ B ∈ p.1, Nonempty ([A] ⊢ s • B) },
    by
      constructor
      · intro A B ⟨C, C_mem_p, ⟨B_entails_sC⟩⟩ ⟨A_entails_B⟩
        use C
        constructor
        · assumption
        · constructor; apply entails.cut [_] <;> assumption
      · intro X hX
        induction X with
        | nil => use 𝔽, false_mem p; constructor; apply entails.false_entails
        | cons A X ih =>
          simp_all only [List.mem_cons, or_true, implies_true, Set.mem_ofPred_eq, forall_const,
            forall_eq_or_imp, List.sum_cons]
          rcases ih with ⟨B, B_mem_p, ⟨X_sum_entails_sB⟩⟩
          rcases hX with ⟨⟨C, C_mem_p, ⟨A_entails_sC⟩⟩, hX⟩
          use B + C, plus_mem B_mem_p C_mem_p
          constructor
          apply entails.plus_entails
          · apply entails.cut [_]
            · assumption
            · apply entails.cut [_]
              · apply entails.entails_plusᵣ (s • B)
                apply entails.id
              · apply (scaleEquivDistribPlus _ _ _).2
          · apply entails.cut [_]
            · assumption
            · apply entails.cut [_]
              · apply entails.entails_plusₗ (s • C)
                apply entails.id
              · apply (scaleEquivDistribPlus _ _ _).2⟩
  mul_smul := sorry
  one_smul := sorry
  smul_zero := sorry
  smul_add := sorry

instance (AP) : IsAddQuantale (CompleteQuantale AP) := sorry

instance (AP) : ContQuantale (CompleteQuantale AP) where
  add_le_smul r s p := by
    intro M ⟨B, B_mem_p, ⟨M_entails_r_plus_s_B⟩⟩
    use r • B
    constructor
    · use B, B_mem_p
      constructor
      apply entails.id
    · use s • B
      constructor
      · use B, B_mem_p
        constructor
        apply entails.id
      · constructor
        apply entails.cut [_]
        · assumption
        · constructor
          apply entails.exchange [] _ _
          rw [List.nil_append]
          apply entails.entails_tensor [_] <;> apply entails.id
  smul_sSup_distrib r S := by
    apply Subtype.ext
    ext M
    constructor
    · intro ⟨B, ⟨p, p_mem_S, B_mem_p⟩, ⟨M_entails_B⟩⟩
      rw [Set.mem_image Subtype.val S] at p_mem_S
      rcases p_mem_S with ⟨p, p_mem_S, hp⟩
      change CompleteQuantale AP at p
      subst hp
      use (r • p).val
      constructor
      · use r • p
        constructor
        · use p
          have : Nonempty (p ∈ S) := ⟨p_mem_S⟩
          simp
        · rfl
      · use B
        constructor
        · assumption
        · constructor
          assumption
    · intro ⟨p', ⟨p, ⟨⟨q, rq_eq_p⟩, hp⟩⟩, M_mem_p⟩
      subst hp p
      rcases M_mem_p with ⟨p, ⟨t, ⟨q_mem_S, rq_eq_t⟩, p_eq_t⟩, M_mem_p⟩
      subst_vars
      rcases M_mem_p with ⟨A, A_mem_q, M_entails_rA⟩
      use A
      constructor
      · use q.val
        constructor
        · use q; constructor
          · assumption
          · rfl
        · assumption
      · assumption

theorem denotation_completeness.{u} (AP : Type u) Γ (A : Formula AP)
    (h : ∀ (α : Type u) [AddCommMonoid α] [CompleteLattice α] [DistribMulAction PosReal α]
      [IsAddQuantale α] [ContQuantale α] (m : AP → α), Γ ⊨ A; m) :
    Nonempty (Γ ⊢ A) := by
  specialize h (CompleteQuantale AP) (CompleteQuantale.ofFormula ∘ Formula.atom)
  simp only [Models.models, entails, Denotation.denotation, linear_denotation_list] at h
  have : linear_denotation (CompleteQuantale.ofFormula ∘ Formula.atom) =
      CompleteQuantale.ofFormula (AP := AP) := by
    ext A
    apply Subtype.ext
    simp [CompleteQuantale.ofFormula]
    induction A <;> simp [linear_denotation, CompleteQuantale.ofFormula, *]
    all_goals sorry
  rw [this] at h
  sorry


end ContQuantale
