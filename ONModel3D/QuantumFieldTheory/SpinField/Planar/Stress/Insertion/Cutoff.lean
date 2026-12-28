module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Separation

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.CFT
open Filter MeasureTheory
open scoped Topology ContDiff

/-! A common cutoff for the center and all magnetic insertions. It omits
magnetic-magnetic as well as magnetic-stress coincidences. -/

/-- Every mask vanishes on a neighborhood of each coincidence. -/
def CutsCollision {n : ℕ} (mask : ℕ → Config 2 (n + 1) → ℝ) : Prop :=
  ∀ j, Continuous (mask j) ∧ ∀ x ∈ tsupport (mask j), Function.Injective x

/-- The omitted part is small *after* integration, uniformly for sufficiently
small point-splitting widths at each sufficiently late cutoff. -/
def SplitTail (G : ScalarStressKernel 2 (Fin 2)) (Δ B : ℝ) {n : ℕ}
    (f : Fin n → SpinTest 2) (A : Point 2 → Tensor)
    (mask : ℕ → Config 2 (n + 1) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
    |∫ p : Point 2 × Config 2 n, (1 - mask j (Fin.cons p.1 p.2)) *
      splitDensity G Δ B f A h p| < ε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
