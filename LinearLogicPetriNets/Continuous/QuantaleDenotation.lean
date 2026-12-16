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
  | exchange => grind
  | cut _ _ h₁ h₂ ih₁ ih₂ => grw [← ih₂, denotation_append, ih₁]; simp
  | @entails_scale Γ _ r _ ih =>
    apply smul_mono r at ih
    simp only [denotation_scale_list, denotation_scale] at *
    grw [← ih]
    simp
  | scale_one_entails => simp_all
  | scale_split _ _ _ ih => grw [← ih]; simp; grind [add_assoc, add_le_add_left, add_comm]
  | entails_tensor h₁ h₂ ih₁ ih₂ => simp only [denotation_append, denotation_tensor]; grw [ih₁, ih₂]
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
end ContQuantale
