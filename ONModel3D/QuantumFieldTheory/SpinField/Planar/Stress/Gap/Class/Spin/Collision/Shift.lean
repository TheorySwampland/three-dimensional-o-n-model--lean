module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Collision.Definition

/-! # Comparing the two centers in a shrinking tensor collision -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin

open Filter QFTInfra.Foundation QFTInfra.CFT
open scoped Topology

/-- Keep the spectator at the last unit axis when exchanging the two
centers. The short displacement is allowed to vary with the radius. -/
def ShiftLimit {ι : Type} (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι)
    (a b : ι) : Prop :=
  ∀ (i j : Fin 3) (r : ℕ → ℝ) (u : ℕ → Point 2) (v : Point 2),
    Tendsto r atTop (𝓝[>] 0) → Tendsto u atTop (𝓝 v) → v ≠ 0 →
      Tendsto (fun n => r n ^ 3 *
        (H 3 ![τ (i,j),a,b] ![r n • u n,0,axis 2] -
          H 3 ![τ (i,j),a,b] ![0,-(r n • u n),axis 2])) atTop (𝓝 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin
end
