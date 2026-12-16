import Mathlib.Tactic

/-!
Typeclasses to define denotation brackets and double turnstile notation.
-/

@[notation_class]
class Denotation (α β γ : Type*) where
  denotation : (α → γ) → β → γ
notation "⟦ " a "; " m " ⟧" => Denotation.denotation m a

@[notation_class]
class Models (α β γ : Type*) where
  models : α → β → γ → Prop
notation Γ " ⊨ " a "; " m => Models.models m Γ a
