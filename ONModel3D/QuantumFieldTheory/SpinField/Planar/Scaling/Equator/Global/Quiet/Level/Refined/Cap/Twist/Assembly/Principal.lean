module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Subchart.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Mesh.Cancel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Formula

/-! Each of the two principal entries has a genuine reading
for every paired unit state. Only its magnetic component is
required to converge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Assembly

open Set Metric Filter
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open Refined.Dyadic (step)
open Cap.Row (self)
open Cap.Local (response)
open Twist.Price (Actual)
open scoped InnerProductSpace Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω : H} {D : VonNeumannAlgebra H}
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {K : Submodule ℂ H} {u κ t' r i o d C : ℝ} {k N : ℕ}

structure Principal (M : Set ℂ → VonNeumannAlgebra H) (Ω : H)
    (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (κ t' r i o : ℝ) {B : VonNeumannAlgebra H} (h : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (F : ℕ → H → ℝ) (W : ℕ → H) (z : H) : Prop where
  aligned : Select.Aligned κ t' (ball 0 r)
  actual : ∀ᶠ n in atTop, Actual h v (F n) (W n)
  sector : z ∈ K
  limit : Tendsto (K.starProjection ∘ W) atTop (𝓝 z)
  reading : ∀ᶠ n in atTop, ∀ x y, ‖x‖ = 1 → Quarter.Pairs h v x y 1 →
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (D : ι → Set ℂ)
      (f : Finset (Finset ι) → ℝ),
      Window.Measurement M x Ω κ (step t' n) (ball 0 r) (Window.ring 0 i o) D f ∧
      ⟪W n,y⟫_ℂ = ((Window.front M x Ω 0 r i o +
        Window.read κ (step t' n) (ball 0 r) D f : ℝ) : ℂ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Assembly
end
