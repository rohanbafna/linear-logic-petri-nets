import Mathlib.Tactic

import LinearLogicPetriNets.List

/-!
Definition of intuitionistic linear logic, some basic theorems.
-/

namespace LinearLogic

variable (AP : Type _)

inductive Formula (AP : Type _) where
| atom : AP → Formula AP
| tensor : Formula AP → Formula AP → Formula AP
| one
| with : Formula AP → Formula AP → Formula AP
| true
| plus : Formula AP → Formula AP → Formula AP
| false
| implies : Formula AP → Formula AP → Formula AP
| of_course : Formula AP → Formula AP
instance : Coe AP (Formula AP) := ⟨Formula.atom⟩

infixl:80 " ⊗ " => Formula.tensor
instance : One (Formula AP) := ⟨Formula.one⟩
infixl:80 " & " => Formula.with
notation "𝕋" => Formula.true
instance : Add (Formula AP) := ⟨Formula.plus⟩
notation "𝔽" => Formula.false
infixl:70 " ⊸ " => Formula.implies
prefix:90 "‼" => Formula.of_course

def List.tensor {AP : Type _} : List (Formula AP) → Formula AP :=
  List.foldr (· ⊗ ·) 1
prefix:90 "⨂ " => List.tensor

@[simp] lemma List.tensor_empty : @List.tensor AP [] = 1 := rfl
@[simp] lemma List.tensor_cons : ⨂ (A :: Γ) = A ⊗ ⨂ Γ := rfl

def List.with {AP : Type _} : List (Formula AP) → Formula AP := List.foldr (· & ·) 𝕋
prefix:90 "& " => List.with

@[simp] lemma List.with_empty {AP} : @List.with AP [] = 𝕋 := rfl
@[simp] lemma List.with_cons : & (A :: Γ) = A & (& Γ) := rfl

def List.of_course {AP : Type _} : List (Formula AP) → List (Formula AP) :=
  List.map Formula.of_course
prefix:90 "‼" => List.of_course

@[simp] lemma List.of_course_empty {AP} : @List.of_course AP [] = [] := rfl
@[simp] lemma List.of_course_cons : ‼ (A :: Γ) = ‼A :: ‼Γ := rfl

set_option quotPrecheck false in
set_option hygiene false in
infixl:50 " ⊢ " => entails
inductive entails {AP : Type _} : List (Formula AP) → Formula AP → Prop where
| id A : [A] ⊢ A
| cut {Γ A Δ B} : Γ ⊢ A → A :: Δ ⊢ B → Γ ++ Δ ⊢ B
| exchange {Δ A B Γ C} : Δ ++ B :: A :: Γ ⊢ C → Δ ++ A :: B :: Γ ⊢ C
| entails_tensor {Γ Δ A B} : Γ ⊢ A → Δ ⊢ B → Γ ++ Δ ⊢ A ⊗ B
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
| of_course_entails_self A : [‼A] ⊢ A
| of_course_entails_one A : [‼A] ⊢ 1
| of_course_entails_tensor A :[‼A] ⊢ (‼A) ⊗ (‼A)
| entails_of_course {A B} : [B] ⊢ A → [B] ⊢ 1 → [B] ⊢ B ⊗ B → [B] ⊢ ‼A

-- Hack to show turnstile in infoview
infix:50 (priority := high) " ⊢ " => entails

theorem entails.refl {AP} : ∀ (A : Formula AP), {A} ⊢ A := entails.id
theorem entails.trans : {A} ⊢ B → {B} ⊢ C → {A} ⊢ C := entails.cut

/- def Equivalent {AP : Type _} (A B : Formula AP) : Prop := {A} ⊢ B ∧ {B} ⊢ A
infix:50 " ⊣⊢ " => Equivalent
theorem Equivalent.refl (A : Formula AP) : A ⊣⊢ A := ⟨entails.refl A, entails.refl A⟩
theorem Equivalent.symm : A ⊣⊢ B → B ⊣⊢ A := And.symm
theorem Equivalent.trans (h₁ : A ⊣⊢ B) (h₂ : B ⊣⊢ C) : A ⊣⊢ C :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩ -/

variable {AP : Type _} {A B C : Formula AP} {Γ Δ : List (Formula AP)}

open entails
theorem permutation_entails : Γ ⊢ A → (Γ.Perm Δ) → Δ ⊢ A := by
  intro h perm
  rw [List.perm_eq_reflTransGenSwap] at perm
  induction perm with
  | refl => simp [*]
  | tail swaps swap ih =>
    rcases swap with ⟨l₁, x, y, l₂⟩
    apply exchange ih

/- theorem entails.equivalent_entails : A ⊣⊢ B → {B} ⊢ C → {A} ⊢ C := by
  rintro ⟨h₁, -⟩ h₂
  apply cut h₁ h₂

theorem entails.entails_equivalent : A ⊣⊢ B → Γ ⊢ B → Γ ⊢ A := by
  rintro ⟨-, h₁⟩ h₂
  rw [← List.append_nil Γ]
  apply cut h₂ h₁

example : Γ ⊢ A ⊸ B → A :: Γ ⊢ B := by
  intro h
  apply entails.cut
  · exact h
  · apply entails.implies_entails (Γ := [A]) (Δ := [])
    · apply entails.id
    · apply entails.id

open entails

theorem of_course_self : A :: Γ ⊢ B → (!A) :: Γ ⊢ B := by
  intro h
  apply permutation_entails
  · apply cut
    · apply of_course_entails_self
    · exact h
  · apply (List.perm_append_singleton (!A) Γ)


theorem of_course_drop : Γ ⊢ B → (!A) :: Γ ⊢ B := by
  intro h
  apply permutation_entails
  · apply cut
    · apply of_course_entails_one A
    · apply one_entails h
  · apply (List.perm_append_singleton (!A) Γ)

theorem of_course_dup : (!A) :: (!A) :: Γ ⊢ B → (!A) :: Γ ⊢ B := by
  intro h
  apply permutation_entails
  · apply cut
    · apply of_course_entails_tensor A
    · apply tensor_entails h
  · apply (List.perm_append_singleton (!A) Γ)

theorem of_course_entails_of_course_of_of_course_entails : [!A] ⊢ B → [!A] ⊢ !B := by
  intro h
  apply entails_of_course
  · exact h
  · apply of_course_entails_one
  · apply cut (of_course_entails_tensor A) (Δ := [])
    apply tensor_entails
    apply entails_tensor h h

theorem of_course_entails_of_course_of_entails : [A] ⊢ B → [!A] ⊢ !B := by
  intro h
  apply of_course_entails_of_course_of_of_course_entails
  exact cut (of_course_entails_self A) h

theorem distrib_of_course_with : (!(A & B)) ⊣⊢ (!A) ⊗ (!B) := by
  constructor
  · apply of_course_dup
    apply entails_tensor (Γ := [_]) (Δ := [_])
    · apply of_course_entails_of_course_of_entails
      apply with_entailsₗ
      apply entails
    .id
    · apply of_course_entails_of_course_of_entails
      apply with_entailsᵣ
      apply entails
    .id
  · have : [!B, !A] ⊢ (A & B) := by
      apply entails_with
      · apply of_course_drop
        apply of_course_entails_self
      · apply exchange (Γ := []) (Δ := [])
        apply of_course_drop
        apply of_course_entails_self
    apply tensor_entails
    apply entails_of_course
    · exact this
    · apply of_course_drop
      apply of_course_entails_one
    · apply of_course_dup
      apply permutation_entails
      · apply of_course_dup
        · apply permutation_entails
          · apply entails_tensor this this
          · symm
            calc
              [!A, !A, !B, !B].Perm [!A, !B, !A, !B] := by
                apply List.Perm.cons
                apply List.Perm.swap
              [!A, !B, !A, !B].Perm [!A, !B, !B, !A] := by
                apply List.Perm.cons
                apply List.Perm.cons
                apply List.Perm.swap
              [!A, !B, !B, !A].Perm [!B, !A, !B, !A] := by
                apply List.Perm.swap
      · symm
        trans
        · apply List.Perm.cons
          apply List.Perm.swap
        · apply List.Perm.swap

theorem entails_iff_tensor_entails : Γ ⊢ A ↔ [⨂ Γ] ⊢ A := by
  suffices ∀ Δ, Γ ++ Δ ⊢ A ↔ ⨂ Γ :: Δ ⊢ A by
    specialize this []
    rw [List.append_nil] at this
    exact this
  intro Δ
  induction Γ generalizing Δ with
  | nil =>
    constructor
    · exact one_entails
    · nth_rw 2 [← List.append_nil Δ]
      apply cut
      apply entails_one
  | cons B Γ ih =>
    constructor
    · simp only [List.cons_append, List.tensor_cons]
      intro h
      apply tensor_entails
      rw [← ih]
      apply permutation_entails
      · exact h
      · rw [List.append_cons, ← List.cons_append]
        apply List.Perm.append_right
        symm
        simp
    · simp only [List.tensor_cons, List.cons_append]
      intro h
      apply permutation_entails (Γ := Γ ++ B :: Δ)
      · rw [ih]
        apply permutation_entails
        · apply cut
          · apply entails_tensor
            · apply entails
            .id B
            · apply entails
            .id (⨂ Γ)
          · exact h
        · apply List.perm_append_comm
      · simp

theorem distrib_of_course_with_list : (!(&& Γ)) ⊣⊢ ⨂ (!! Γ) := by
  constructor
  · induction Γ
    · simp only [List.with_empty, List.of_course_empty, List.tensor_empty]
      apply of_course_drop
      apply entails_one
    · simp only [List.with_cons, List.of_course_cons, List.tensor_cons]
      apply equivalent_entails distrib_of_course_with
      apply tensor_entails
      apply entails_tensor (Γ := [_]) (Δ := [_])
      · apply entails
      .id
      · assumption
  · rw [← entails_iff_tensor_entails]
    induction Γ
    · simp only [List.of_course_empty, List.with_empty]
      apply entails_of_course
      · apply entails_true
      · apply entails_one
      · apply entails_tensor (entails_true []) (entails_true [])
    · simp only [List.of_course_cons, List.with_cons]
      apply entails_equivalent distrib_of_course_with
      apply permutation_entails
      · apply entails_tensor
        · apply entails
        .id
        · assumption
      · simp

theorem of_course_entails_of_course_of_of_course_entails_list : !! Γ ⊢ B → !! Γ ⊢ !B := by
  intro h
  rw [entails_iff_tensor_entails] at *
  apply equivalent_entails distrib_of_course_with_list.symm
  apply of_course_entails_of_course_of_of_course_entails
  exact equivalent_entails distrib_of_course_with_list h


-- Exercise 1
example : Γ ⊢ A & B → Γ ⊢ A := by
  intro h
  apply cut h (Δ := [])
  apply with_entailsₗ
  constructor

example : A ⊗ B :: Γ ⊢ C → B :: A :: Γ ⊢ C := by
  intro h
  apply permutation_entails
  · apply cut (entails_tensor (entails
  .id A) (entails
  .id B)) h
  · apply List.perm_append_comm

example : [(A ⊕ B) ⊸ C] ⊢ (A ⊸ C) & (B ⊸ C) := by
  apply entails_with
  · apply entails_implies
    apply exchange []
    apply implies_entails (Γ := [_]) (Δ := [])
    · apply entails_plusₗ
      apply entails
    .id
    · apply entails
    .id
  · apply entails_implies
    apply exchange []
    apply implies_entails (Γ := [_]) (Δ := [])
    · apply entails_plusᵣ
      apply entails
    .id
    · apply entails
    .id

example : A ⊗ (B ⊕ C) ⊣⊢ (A ⊗ B) ⊕ (A ⊗ C) := by
  constructor
  · apply tensor_entails
    apply plus_entails
    · apply entails_plusₗ
      apply entails_tensor (Δ := [_]) <;> apply entails
    .id
    · apply entails_plusᵣ
      apply entails_tensor (Δ := [_]) <;> apply entails
    .id
  · apply plus_entails <;> apply tensor_entails <;> apply entails_tensor (Δ := [_]) <;>
    try apply entails
  .id
    · apply entails_plusₗ; apply entails
    .id
    · apply entails_plusᵣ; apply entails
    .id -/

end LinearLogic
