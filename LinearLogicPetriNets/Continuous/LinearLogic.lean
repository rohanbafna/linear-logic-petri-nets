import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Positive.Field

/-!
Continuous version of linear logic
-/
abbrev PosReal := {x : ℝ // 0 < x}

namespace LinearLogicCont

inductive Formula (AP : Type _) where
| atom : AP → Formula AP
| scale : PosReal → Formula AP → Formula AP
| tensor : Formula AP → Formula AP → Formula AP
| one
| with : Formula AP → Formula AP → Formula AP
| true
| plus : Formula AP → Formula AP → Formula AP
| false
| implies : Formula AP → Formula AP → Formula AP

variable {AP : Type*}

instance : Coe AP (Formula AP) := ⟨Formula.atom⟩
infixl:70 " ⊗ " => Formula.tensor
instance : One (Formula AP) := ⟨Formula.one⟩
infixl:80 " & " => Formula.with
notation "𝕋" => Formula.true
instance : Add (Formula AP) := ⟨Formula.plus⟩
instance : Zero (Formula AP) := ⟨Formula.false⟩
notation "𝔽" => Formula.false
infixl:70 " ⊸ " => Formula.implies
instance : SMul PosReal (Formula AP) := ⟨Formula.scale⟩

namespace _root_.List
instance : SMul PosReal (List (Formula AP)) where
  smul := List.map ∘ Formula.scale
@[simp] lemma smul_empty (r : PosReal) : r • ([] : List (Formula AP)) = [] := rfl
@[simp] lemma smul_cons (r : PosReal) (x : Formula AP) xs : r • (x :: xs) = r • x :: r • xs := rfl
end _root_.List

noncomputable instance [DecidableEq AP] : DecidableEq (Formula AP) := by
  intro p; induction p <;> intro q <;> induction q <;> simpa using by infer_instance

set_option quotPrecheck false in
set_option hygiene false in
infixl:50 " ⊢ " => entails

inductive entails {AP : Type*} : List (Formula AP) → Formula AP → Type _ where
| id A : [A] ⊢ A
| scale_scale_entails_scale (r s : PosReal) A : [r • s • A] ⊢ (r * s) • A
| scale_distrib_plus (r : PosReal) A B : [r • (A + B)] ⊢ r • A + r • B
| scale_distrib_tensor (r : PosReal) A B : [r • (A ⊗ B)] ⊢ r • A ⊗ r • B
| exchange {A B C} Γ Δ : Γ ++ A :: B :: Δ ⊢ C → Γ ++ B :: A :: Δ ⊢ C
| cut {Δ B} Γ A : Γ ⊢ A → A :: Δ ⊢ B → Γ ++ Δ ⊢ B
| entails_scale {Γ A} (r : PosReal) : r⁻¹ • Γ ⊢ A → Γ ⊢ r • A
| scale_one_entails {A Γ B} : A :: Γ ⊢ B → (1 : PosReal) • A :: Γ ⊢ B
| scale_split {Γ A B} (s r : PosReal) : s • A :: r • A :: Γ ⊢ B → (r + s) • A :: Γ ⊢ B
| entails_tensor {Δ A B} Γ : Γ ⊢ A → Δ ⊢ B → Γ ++ Δ ⊢ A ⊗ B
| tensor_entails {Γ A B C} : A :: B :: Γ ⊢ C → A ⊗ B :: Γ ⊢ C
| entails_one : [] ⊢ 1
| one_entails {Γ A} : Γ ⊢ A → 1 :: Γ ⊢ A
| entails_with {Γ A B} : Γ ⊢ A → Γ ⊢ B → Γ ⊢ A & B
| with_entailsₗ {Γ A B C} : A :: Γ ⊢ C → A & B :: Γ ⊢ C
| with_entailsᵣ {Γ A B C} : B :: Γ ⊢ C → A & B :: Γ ⊢ C
| entails_true Γ : Γ ⊢ 𝕋
| entails_plusₗ {Γ A} B : Γ ⊢ A → Γ ⊢ A + B
| entails_plusᵣ {Γ} A {B} : Γ ⊢ B → Γ ⊢ A + B
| plus_entails {Γ A B C} : A :: Γ ⊢ C → B :: Γ ⊢ C → (A + B) :: Γ ⊢ C
| false_entails Γ A : 𝔽 :: Γ ⊢ A
| entails_implies {Γ A B} : A :: Γ ⊢ B → Γ ⊢ A ⊸ B
| implies_entails {Γ Δ A B C} : Γ ⊢ A → B :: Δ ⊢ C → A ⊸ B :: Γ ++ Δ ⊢ C
infix:50 (priority := high) " ⊢ " => entails

variable (r s : PosReal) (A B : Formula AP)

def Equivalence (A B : Formula AP) := [A] ⊢ B × [B] ⊢ A

noncomputable def scaleScaleEquivScale : Equivalence (r • s • A) ((r * s) • A) :=
  ⟨entails.scale_scale_entails_scale _ _ _,
    by
      apply entails.entails_scale
      apply entails.cut [_]
      · apply entails.scale_scale_entails_scale
      · simpa using entails.id _⟩

noncomputable def scaleEquivDistribPlus : Equivalence (r • (A + B)) (r • A + r • B) :=
  ⟨entails.scale_distrib_plus _ _ _,
    by
      apply entails.entails_scale
      apply entails.cut [_]
      · apply entails.scale_distrib_plus
      · apply entails.plus_entails
        on_goal 1 => apply entails.entails_plusₗ
        on_goal 2 => apply entails.entails_plusᵣ
        all_goals (
          apply entails.cut [_]
          · apply entails.scale_scale_entails_scale
          · simpa using (entails.scale_one_entails (entails.id _))
        )⟩

noncomputable def scaleEquivDistribTensor : Equivalence (r • (A ⊗ B)) (r • A ⊗ r • B) :=
  ⟨entails.scale_distrib_tensor _ _ _,
    by
      apply entails.entails_scale
      apply entails.cut [_]
      · apply entails.scale_distrib_tensor
      · apply entails.tensor_entails
        apply entails.entails_tensor [_]
        all_goals (
          apply entails.cut [_]
          · apply entails.scale_scale_entails_scale
          · simpa using (entails.scale_one_entails (entails.id _))
        )⟩

inductive Formula.PlusFree : Formula AP → Prop where
| atom a : (Formula.atom a).PlusFree
| scale (r : PosReal) (A : Formula AP) : A.PlusFree → (r • A).PlusFree
| tensor (A B : Formula AP) : A.PlusFree → B.PlusFree → (A ⊗ B).PlusFree
| one : (1 : Formula AP).PlusFree
| with (A B : Formula AP) : A.PlusFree → B.PlusFree → (A & B).PlusFree
| true : (𝕋 : Formula AP).PlusFree
| false : (𝔽 : Formula AP).PlusFree
| implies (A B : Formula AP) : A.PlusFree → B.PlusFree → (A ⊸ B).PlusFree

end LinearLogicCont
