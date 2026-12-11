import Mathlib.Tactic
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Group.Monoid
import LinearLogicPetriNets.Discrete.LinearLogic
import LinearLogicPetriNets.DenotationNotation

/-!
Interpretation of linear logic in commutative unital quantales.
-/

namespace Quantale

variable {α AP : Type*} [CommMonoid α] [CompleteLattice α] [IsQuantale α]

@[simps]
def of_course_denotation (a : α) : OrderHom α α :=
  ⟨fun x ↦ 1 ⊓ a ⊓ (x * x), by
    intro x y x_le_y
    simp only [le_inf_iff]
    and_intros
    · simp [inf_assoc]
    · apply inf_le_of_left_le
      apply inf_le_right
    · apply inf_le_of_right_le
      grw [mul_le_mul_left x_le_y x, mul_le_mul_right x_le_y y]⟩

open LinearLogic

def linear_denotation (m : AP → α) : Formula AP → α
| (atom : AP) => m atom
| a ⊗ b => linear_denotation m a * linear_denotation m b
| 1 => 1
| a & b => linear_denotation m a ⊓ linear_denotation m b
| 𝕋 => ⊤
| .plus a b => linear_denotation m a ⊔ linear_denotation m b
| 𝔽 => ⊥
| a ⊸ b => sSup {c : α | c * (linear_denotation m a) ≤ (linear_denotation m b)}
| .of_course a => (of_course_denotation (linear_denotation m a)).gfp
instance : Denotation AP (Formula AP) α := ⟨linear_denotation⟩

variable (m : AP → α)

@[simp]
lemma denotation_atom (x : AP) : ⟦ LinearLogic.Formula.atom x; m ⟧ = m x := rfl
@[simp]
lemma denotation_tensor (a b : Formula AP) : ⟦ a ⊗ b; m ⟧ = ⟦ a; m ⟧ * ⟦ b; m ⟧ := rfl
@[simp]
lemma denotation_one : ⟦ (1 : Formula AP); m ⟧ = 1 := rfl
@[simp]
lemma denotation_with (a b : Formula AP) : ⟦ a & b; m ⟧ = ⟦ a; m ⟧ ⊓ ⟦ b; m ⟧ := rfl
@[simp]
lemma denotation_true : ⟦ (𝕋 : Formula AP); m ⟧ = ⊤ := rfl
@[simp]
lemma denotation_plus (a b : Formula AP) : ⟦ a + b; m ⟧ = ⟦ a; m ⟧ ⊔ ⟦ b; m ⟧ := rfl
@[simp]
lemma denotation_false : ⟦ (𝔽 : Formula AP); m ⟧ = ⊥ := rfl
@[simp]
lemma denotation_implies (a b : Formula AP) x :
    x ≤ ⟦ a ⊸ b; m ⟧ ↔ x * ⟦ a; m ⟧ ≤ ⟦ b; m ⟧ := by
  constructor
  · intro h; grw [h]; simp [Denotation.denotation, linear_denotation, sSup_mul_distrib]
  · intro h
    simp only [Denotation.denotation, linear_denotation] at *
    apply le_sSup
    simp [h]
@[simp]
lemma denotation_of_course_le_one (a : Formula AP) : ⟦ ‼a; m ⟧ ≤ 1 := by
  simp only [Denotation.denotation, linear_denotation]
  apply OrderHom.gfp_le
  simp only [of_course_denotation_coe, le_inf_iff, and_imp]
  intros
  simp [*]
@[simp]
lemma denotation_of_course_le_self (a : Formula AP) : ⟦ ‼a; m ⟧ ≤ ⟦ a; m ⟧ := by
  simp only [Denotation.denotation, linear_denotation]
  apply OrderHom.gfp_le
  simp only [of_course_denotation_coe, le_inf_iff, and_imp]
  intros
  simp [*]
@[simp]
lemma denotation_of_course_le_prod (a : Formula AP) : ⟦ ‼a; m ⟧ ≤ ⟦ ‼a; m ⟧ * ⟦ ‼a; m ⟧ := by
  simp only [Denotation.denotation, linear_denotation]
  apply OrderHom.gfp_le
  simp only [of_course_denotation_coe, le_inf_iff, and_imp]
  intros b _ _ b_le_b_mul_b
  grw [b_le_b_mul_b]
  apply mul_le_mul' <;> (apply OrderHom.le_gfp; simp [*])
lemma le_denotation_of_course (a : Formula AP) q : q ≤ 1 → q ≤ ⟦ a; m ⟧ → q ≤ q * q →
    q ≤ ⟦ ‼a; m ⟧ := by
  simp only [Denotation.denotation, linear_denotation]
  intros
  apply OrderHom.le_gfp
  simp [*]

def _root_.List.linear_denotation (Γ : List (Formula AP)) : α := (Γ.map (⟦ ·; m ⟧)).prod
instance : Denotation AP (List (Formula AP)) α := ⟨List.linear_denotation⟩

@[simp]
lemma _root_.List.denotation_empty : ⟦ ([] : List (Formula AP)); m ⟧ = 1 := rfl
@[simp]
lemma _root_.List.denotation_cons (a : List (Formula AP)) (x : Formula AP) :
    ⟦ x :: a; m ⟧ = ⟦ x; m ⟧ * ⟦ a; m ⟧ := rfl
@[simp]
lemma _root_.List.denotation_append (a b : List (Formula AP)) :
    ⟦ a ++ b; m ⟧ = ⟦ a; m ⟧ * ⟦ b; m ⟧ := by
  simp [Denotation.denotation, List.linear_denotation]

def entails (m : AP → α) (Γ : List (Formula AP)) (a : Formula AP) : Prop := ⟦ Γ; m ⟧ ≤ ⟦ a; m ⟧
instance : Models (AP → α) (List (Formula AP)) (Formula AP) := ⟨entails⟩

theorem denotation_soundness {Γ} {a : Formula AP} {m : AP → α} : Γ ⊢ a → Γ ⊨ a; m := by
  simp only [Models.models, entails]
  intro h; induction h with
  | id x => simp
  | cut _ _ ih₁ ih₂ =>
    simp only [List.denotation_cons, List.denotation_append] at *
    grw [← ih₂, ih₁, mul_comm]
  | exchange h ih =>
    simp at *
    grind
  | entails_tensor _ _ ih₁ ih₂ =>
    simp only [List.denotation_append, denotation_tensor] at *
    grw [← ih₁, ih₂, mul_comm]
  | tensor_entails _ ih =>
    grw [← ih]
    simp
    grind
  | entails_one => simp
  | one_entails => simp [*]
  | entails_with => simp [*]
  | with_entailsₗ _ ih =>
    grw [← ih]
    simp only [List.denotation_cons, denotation_with]
    apply mul_left_mono
    simp
  | with_entailsᵣ _ ih =>
    grw [← ih]
    simp only [List.denotation_cons, denotation_with]
    apply mul_left_mono
    simp
  | entails_true => simp
  | entails_plusₗ _ _ ih => grw [ih]; simp
  | entails_plusᵣ _ _ ih => grw [ih]; simp
  | plus_entails => simp_all [sup_mul_distrib]
  | false_entails => simp
  | entails_implies _ ih => simp_all [mul_comm]
  | @implies_entails _ _ a b _  _ _ ih₁ ih₂ =>
    grw [← ih₂]
    simp only [List.cons_append, List.denotation_cons, List.denotation_append]
    have := le_refl ⟦a ⊸ b; m⟧
    rw [denotation_implies] at this
    grw [ih₁, ← this]
    grind
  | of_course_entails_one => simp
  | of_course_entails_self => simp
  | of_course_entails_tensor => simp
  | entails_of_course => grw [← le_denotation_of_course] <;> simp_all

end Quantale
