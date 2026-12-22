module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Path

/-! The ordinary finite XY bridge restricted to paths missing a fixed
observed set, with an arbitrary terminal partition function. Only the
off-set spins will be integrated in the conditional partition of
`continuity/predict-ward.md`, (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge

open scoped ENNReal

variable {I E : Type} [Fintype E] [DecidableEq I] (g : Graph I E)

/-- Unnormalized mass, with the terminal stay included. The start and
endpoint must both avoid the observed set. -/
def restrictedMass (S : Finset I) (Z : (I → ℝ) → ℝ) (a b : I) : ℝ≥0∞ :=
  ∑' v : List I, if finish a v = b ∧ ∀ i ∈ a :: v, i ∉ S then
    run g a v (hold b (fun h => ENNReal.ofReal (Z (h 0)))) (initial 1) else 0

theorem restrictedMass_zero (S : Finset I) (Z : (I → ℝ) → ℝ) {a b : I}
    (h : a ∈ S ∨ b ∈ S) : restrictedMass g S Z a b = 0 := by
  unfold restrictedMass
  refine tsum_eq_zero_iff.mpr fun v => ite_eq_right fun ⟨he,hn⟩ => ?_
  rcases h with h | h
  · exact hn a List.mem_cons_self h
  · exact hn b (he ▸ finish_mem a v) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge
end
