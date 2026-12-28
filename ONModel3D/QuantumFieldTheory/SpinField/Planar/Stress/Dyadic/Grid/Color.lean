module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Build
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Rotation

/-! # Color covariance of the two signal channels -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open QFTInfra.Foundation

local notation "Rotation" => SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2

/-- The two outputs of each position form an ordinary color vector.
The same law holds for each normalized velocity. -/
structure ColorCovariant {I : Type} (T : Table I) : Prop where
  signal : ∀ O : Rotation, ∀ i σ, (WithLp.toLp 2 fun j =>
    T.signal (i,j) (rotateConfig O σ)) = O (WithLp.toLp 2 fun j => T.signal (i,j) σ)
  velocity : ∀ O : Rotation, ∀ i b σ, (WithLp.toLp 2 fun j =>
    T.velocity i b j (rotateConfig O σ)) = O (WithLp.toLp 2 fun j => T.velocity i b j σ)

theorem field_rotate (s : Finset Site) (w : Site → ℝ) (O : Rotation)
    (σ : SpinConfiguration 2) :
    (WithLp.toLp 2 fun j => Signal.field s w j (rotateConfig O σ)) =
      O (WithLp.toLp 2 fun j => Signal.field s w j σ) := by
  have he (τ : SpinConfiguration 2) :
      (WithLp.toLp 2 fun j => Signal.field s w j τ) = (weightedSpin s w τ : SpinSpace 2) := by
    ext j
    exact Signal.field_eq_weightedSpin s w j τ
  exact (he _).trans ((weightedSpin_rotate O s w σ).trans (congrArg O (he σ).symm))

theorem Window.channel_rotate (W : Window) (ν : Law) (r : ℕ)
    (k ℓ : ℝ) (g : SpinGroup 3) (u : ℝ) (z : Point 2) (b : Option Posterior.Axis)
    (O : Rotation) (σ : SpinConfiguration 2) :
    (WithLp.toLp 2 fun j => W.channel ν r k ℓ g u z b j (rotateConfig O σ)) =
      O (WithLp.toLp 2 fun j => W.channel ν r k ℓ g u z b j σ) :=
  field_rotate _ _ O σ

theorem Net.table_color (W : Window) (ν : Law) (H : Marks) (k : ℕ)
    (ℓ M : ℝ) (ω : Net.Public H) : ColorCovariant (Net.table W ν H k ℓ M ω) where
  signal O i σ := W.channel_rotate ν (Net.reach ℓ M) k ℓ ω.2.1 (H.height ω.2.2 i)
    (Net.center k ℓ ω.1 ω.2.1 i) none O σ
  velocity O i b σ := W.channel_rotate ν (Net.reach ℓ M) k ℓ ω.2.1 (H.height ω.2.2 i)
    (Net.center k ℓ ω.1 ω.2.1 i) (some b) O σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
