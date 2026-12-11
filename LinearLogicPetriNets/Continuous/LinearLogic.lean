import Mathlib.Basic.NNReal.Defs
import Mathlib.Data.Finsupp.Defs
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Data.Finsupp.SMul
import Mathlib.Data.Finsupp.SMulWithZero

/-!
Continuous version of linear logic
-/
namespace LinearLogicCont
open NNReal

abbrev RealMultiset (α : Type _) := α →₀ ℝ≥0

noncomputable instance (α M) [Zero M] [One M] : Singleton α (Finsupp α M) where
  singleton x := Finsupp.single x 1
noncomputable instance (α M) [AddZeroClass M] [One M] : Insert α (Finsupp α M) where
  insert x xs := {x} + xs

inductive Formula (AP : Type _) where
| atom : AP → Formula AP
| scale : ℝ≥0 → Formula AP → Formula AP
| tensor : Formula AP → Formula AP → Formula AP
| one
| with : Formula AP → Formula AP → Formula AP
| true
| plus : Formula AP → Formula AP → Formula AP
| false
| implies : Formula AP → Formula AP → Formula AP

variable (AP : Type _)

instance : Coe AP (Formula AP) := ⟨Formula.atom⟩
infixl:70 " ⊗ " => Formula.tensor
instance : One (Formula AP) := ⟨Formula.one⟩
infixl:80 " & " => Formula.with
notation "𝕋" => Formula.true
instance : Add (Formula AP) := ⟨Formula.plus⟩
notation "𝔽" => Formula.false
infixl:70 " ⊸ " => Formula.implies
instance : SMul ℝ≥0 (Formula AP) := ⟨Formula.scale⟩

noncomputable instance [DecidableEq AP] : DecidableEq (Formula AP) := by
  intro p; induction p <;> intro q <;> induction q <;> simpa using by infer_instance

set_option quotPrecheck false in
set_option hygiene false in
infixl:50 " ⊢ " => entails

inductive entails {AP : Type _} : RealMultiset (Formula AP) → Formula AP → Type _ where
| id A : {A} ⊢ A
| cut {Δ B} Γ A : Γ ⊢ A → {A} + Δ ⊢ B → Γ + Δ ⊢ B
| entails_scale {Γ A} (r : ℝ≥0) : r ≠ 0 → r⁻¹ • Γ ⊢ A → Γ ⊢ r • A
-- This rule just makes 0 • A equivalent to 1.
| entails_scale_zero {Γ} A : Γ ⊢ 1 → Γ ⊢ (0 : ℝ≥0) • A
| scale_entails {Γ A B} (r : ℝ≥0) : Γ + r • {A} ⊢ B → Γ + {r • A} ⊢ B
| entails_tensor {Γ Δ A B} : Γ ⊢ A → Δ ⊢ B → Γ + Δ ⊢ A ⊗ B
| tensor_entails {Γ A B C} : {A, B} + Γ ⊢ C → {A ⊗ B} + Γ ⊢ C
| entails_one : 0 ⊢ 1
| one_entails {Γ A} : Γ ⊢ A → {1} + Γ ⊢ A
| entails_with {Γ A B} : Γ ⊢ A → Γ ⊢ B → Γ ⊢ A & B
| with_entailsₗ {Γ A B C} : {A} + Γ ⊢ C → {A & B} + Γ ⊢ C
| with_entailsᵣ {Γ A B C} : {B} + Γ ⊢ C → {A & B} + Γ ⊢ C
| entails_true Γ : Γ ⊢ 𝕋
| entails_plusₗ {Γ A} B : Γ ⊢ A → Γ ⊢ A + B
| entails_plusᵣ {Γ} A {B} : Γ ⊢ B → Γ ⊢ A + B
| plus_entails {Γ A B C} : {A} + Γ ⊢ C → {B} + Γ ⊢ C → {A + B} + Γ ⊢ C
| false_entails Γ A : {𝔽} + Γ ⊢ A
| entails_implies {Γ A B} : {A} + Γ ⊢ B → Γ ⊢ A ⊸ B
| implies_entails {Γ Δ A B C} : Γ ⊢ A → {B} + Δ ⊢ C → {A ⊸ B} + Γ + Δ ⊢ C
infix:50 (priority := high) " ⊢ " => entails

/- Compatibility of scale and tensor -/
open entails in
noncomputable example (r s : ℝ≥0) (A : Formula AP) : {r • A ⊗ s • A} ⊢ (r + s : ℝ≥0) • A := by
  rw [← add_zero {_}]
  apply tensor_entails
  rw [add_zero]
  apply scale_entails (Γ := {r • A})
  rw [add_comm]
  apply scale_entails (Γ := s • {A})
  simp only [singleton, Finsupp.smul_single, smul_eq_mul, mul_one, add_comm, ← Finsupp.single_add]
  rw [← Finsupp.smul_single_one]
  by_cases h : r + s = 0
  · simp only [add_eq_zero] at h
    rcases h
    subst_vars
    simp only [add_zero, zero_smul]
    apply entails_scale_zero
    apply entails_one
  · apply entails_scale
    · exact h
    · rw [inv_smul_smul₀ h]
      apply entails.id

open entails in
noncomputable example (A : Formula AP) : {(2 : ℝ≥0) • A} ⊢ A ⊗ A := by
  rw [← zero_add {2 • A}]
  apply scale_entails
  simp only [singleton, Finsupp.smul_single, smul_eq_mul, two_mul, Finsupp.single_add, zero_add]
  apply entails_tensor <;> constructor

end LinearLogicCont
