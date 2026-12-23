module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Linked

/-! Step one of the chain argument. The sites are chosen once for the whole countable family of marks, and every limit below is taken along the same ultrafilter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Filter Signed
open scoped ENNReal Topology
variable {P ι : Type} {U : Ultrafilter ι} {A : ι → Place P} {C : P → ℝ} {D : ℝ}

/-- There are sites of positive weight at which the masses of all legs, arms, pairings and tails
converge. The limits are nonnegative and symmetric, the mixed pairing is the limit of a quarter of
the connected expectation, the composite leg inequality holds for all finite nonnegative
combinations, and the centred square is nonnegative for every real centre. -/
theorem Regular.exists_numbers (h : Regular A C D U) :
    ∃ (x : ∀ i, (A i).I) (N : Numbers P), (∀ i, 0 < (A i).weight (x i)) ∧ Attains A U x N ∧
      (∀ p k q, Tendsto (fun i => (A i).double (x i) * ((A i).linked (x i) ((A i).leg p)
        ((A i).mark k) ((A i).leg q)/4)) U (𝓝 (N.cross p k q))) ∧
      N.Symmetric ∧ N.Composite ∧ N.Centred := by
  obtain ⟨x,h₀,hx⟩ := h.quiet
  obtain ⟨N,hN⟩ := h.attains hx
  exact ⟨x,N,h₀,hN,h.linked_limit hx hN,hN.symmetric,h.composite hx hN,hN.centred⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
