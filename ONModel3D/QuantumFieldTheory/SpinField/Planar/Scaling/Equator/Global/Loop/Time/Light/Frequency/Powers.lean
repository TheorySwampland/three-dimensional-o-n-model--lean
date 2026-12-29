module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Energy.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Act

/-! # Bounded sections of transfer powers -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

/-- A family of contractions raised to the transfer step counts is uniformly bounded. -/
def powers {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℂ (E i)] (A : ∀ i, E i →L[ℂ] E i) (hn : ∀ i, ‖A i‖ ≤ 1)
    (r : ι → ℝ) (s : ℝ) : Ultra.operators E :=
  ⟨fun i => A i ^ Energy.ticks (r i) s, ⟨1, fun i => by
    change ‖A i ^ Energy.ticks (r i) s‖ ≤ 1
    by_cases h : Energy.ticks (r i) s = 0
    · rw [h, pow_zero]
      exact ContinuousLinearMap.norm_id_le
    · exact (norm_pow_le' (A i) (Nat.pos_of_ne_zero h)).trans (pow_le_one₀ (norm_nonneg _) (hn i))⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
