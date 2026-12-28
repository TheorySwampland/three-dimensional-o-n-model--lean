module

public import QFTInfra.Foundation.TestFunction

/-!
# Tempered correlation functions on joint Schwartz tests
-/

@[expose] public section
noncomputable section
namespace QFTInfra.Field.CorrelationFunction

open QFTInfra.Foundation

/-- A scalar distribution for every order, including the contact terms. -/
abbrev ScalarDistribution (d : ℕ) : Type := (n : ℕ) → Test d n →L[ℂ] ℂ

/-- One joint tempered distribution for each ordered list of components. -/
abbrev JointDistribution (d : ℕ) (Label : Type*) : Type _ :=
  (n : ℕ) → (Fin n → Label) → Test d n →L[ℂ] ℂ

end QFTInfra.Field.CorrelationFunction
end
