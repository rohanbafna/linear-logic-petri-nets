import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Module.Defs
import Mathlib.Basic.NNReal.Defs
import LinearLogicPetriNets.Continuous.LinearLogic
import LinearLogicPetriNets.DenotationNotation

/-!
Continuous linear logic is modeled by an analog of quantales, which we call continuous quantales.
Continuous quantales are quantales that are ℝ≥0 semimodules respecting the order.
-/

open NNReal

/-- A continuous quantale is a quantale that is also a ℝ≥0-semimodule, where scalar multiplication
  distributes over supremum. -/
class IsContQuantale (α : Type*) [AddCommMonoid α] [CompleteLattice α] [Module ℝ≥0 α]
    [IsAddQuantale α] where
  smul_sSup_distrib (r : ℝ≥0) (s : Set α) : r • sSup s = ⨆ y ∈ s, r • y

variable? {α : Type*} [IsContQuantale α] => {α : Type*} [AddCommMonoid α] [CompleteLattice α]
  [Module ℝ≥0 α] [IsAddQuantale α] [IsContQuantale α]

namespace IsContQuantale

@[gcongr]
theorem smul_mono (r : ℝ≥0) : Monotone (fun (x : α) => r • x) := by
  intro x y h
  rw [← right_eq_sup] at *
  nth_rw 1 [h]
  simp only
  have : x ⊔ y = sSup {x, y} := by simp
  rw [this, smul_sSup_distrib, iSup_insert, iSup_singleton]

variable {AP : Type*}

open LinearLogicCont

variable (m : AP → α)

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
omit [IsAddQuantale α] [IsContQuantale α]
@[simp]
lemma denotation_atom (x : AP) : ⟦ Formula.atom x; m ⟧ = m x := rfl
@[simp]
lemma denotation_scale (r : ℝ≥0) (a : Formula AP) : ⟦ r • a; m ⟧ = r • ⟦ a; m ⟧ := rfl
@[simp]
lemma denotation_tensor (a b : Formula AP) : ⟦ a ⊗ b; m ⟧ = ⟦ a; m ⟧ + ⟦ b; m ⟧ := rfl
@[simp]
lemma denotation_one : ⟦ (1 : Formula AP); m ⟧ = 0 := rfl
@[simp]
lemma denotation_with (a b : Formula AP) : ⟦ a & b; m ⟧ = ⟦ a; m ⟧ ⊓ ⟦ b; m ⟧ := rfl
@[simp]
lemma denotation_true : ⟦ (𝕋 : Formula AP); m ⟧ = ⊤ := rfl
@[simp]
lemma denotation_plus (a b : Formula AP) : ⟦ a + b; m ⟧ = ⟦ a; m ⟧ ⊔ ⟦ b; m ⟧ := rfl
@[simp]
lemma denotation_false : ⟦ (𝔽 : Formula AP); m ⟧ = ⊥ := rfl
end
omit [IsContQuantale α] in
@[simp]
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
def linear_denotation_realmultiset : RealMultiset (Formula AP) → α :=
  Finsupp.sum (g := fun A r => r • ⟦ A; m ⟧)
instance : Denotation AP (RealMultiset (Formula AP)) α := ⟨linear_denotation_realmultiset⟩
section
omit [IsAddQuantale α] [IsContQuantale α]
attribute [local simp] Denotation.denotation linear_denotation_realmultiset
@[simp]
lemma denotation_zero : ⟦ (0 : RealMultiset (Formula AP)); m ⟧ = 0 := by simp
@[simp]
lemma denotation_singleton (a : Formula AP) :
    ⟦ ({a} : RealMultiset (Formula AP)); m ⟧ = ⟦ a; m ⟧ := by simp [Singleton.singleton]
@[simp]
lemma denotation_add (Γ Δ : RealMultiset (Formula AP)) :
    ⟦ Γ + Δ; m ⟧ = ⟦ Γ; m ⟧ + ⟦ Δ; m ⟧ := by
  simp only [Denotation.denotation, linear_denotation_realmultiset]
  classical apply Finsupp.sum_add_index
  · simp
  · intros; apply Module.add_smul
@[simp]
lemma denotation_insert (a : Formula AP) (Γ : RealMultiset (Formula AP)) :
    ⟦ Insert.insert a Γ; m ⟧ = ⟦ a; m ⟧ + ⟦ Γ; m ⟧ := by
  simp only [Insert.insert, denotation_add, denotation_singleton]
@[simp]
lemma denotation_scale_multiset (r : ℝ≥0) (Γ : RealMultiset (Formula AP)) :
    ⟦ r • Γ; m ⟧ = r • ⟦ Γ; m ⟧ := by
  simp only [Denotation.denotation, linear_denotation_realmultiset]
  rw [Finsupp.smul_sum, Finsupp.sum_smul_index]
  · simp [← smul_assoc]
  · simp
end

/-!
Semantic entailment Γ ⊨ a, like for the discrete case, means that ⟦ Γ ⟧ ≤ ⟦ a ⟧.
-/
def entails (m : AP → α) (Γ : RealMultiset (Formula AP)) (a : Formula AP) : Prop :=
  ⟦ Γ; m ⟧ ≤ ⟦ a; m ⟧
instance : Models (AP → α) (RealMultiset (Formula AP)) (Formula AP) := ⟨entails⟩

/-!
The denotation of continuous linear logic formulas as elements of continuous quantales is sound.
-/
theorem denotation_soundness {Γ} {a : Formula AP} {m : AP → α} : Γ ⊢ a → Γ ⊨ a; m := by
  simp only [Models.models, entails]
  intro h
  induction h with
  | id => simp
  | cut _ _ h₁ h₂ ih₁ ih₂ => grw [← ih₂, denotation_add, ih₁]; simp
  | entails_scale r r_ne_0 h ih => grw [denotation_scale, ← ih]; simp [r_ne_0]
  | entails_scale_zero => simp_all
  | scale_entails => simp_all
  | entails_tensor h₁ h₂ ih₁ ih₂ => simp only [denotation_add, denotation_tensor]; grw [ih₁, ih₂]
  | tensor_entails h ih => grw [← ih]; simp
  | entails_one => simp
  | one_entails => simp [*]
  | entails_with => simp [*]
  | with_entailsₗ _ ih =>
    grw [← ih]
    simp only [denotation_add, denotation_singleton, denotation_with]
    apply add_left_mono
    simp
  | with_entailsᵣ _ ih =>
    grw [← ih]
    simp only [denotation_add, denotation_singleton, denotation_with]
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
    simp only [denotation_add, denotation_singleton]
    have := le_refl ⟦a ⊸ b; m⟧
    rw [denotation_implies] at this
    grw [ih₁, ← this]
end IsContQuantale
