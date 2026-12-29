module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Slit.Window

/-! Two remote readings with the same prior at the ends of the slit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Slit

open Set Filter MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Opening.Guard (spot Flat)
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)

open UniqueCFT.Entropy.Partition
open scoped Topology

def Test (f : Curve) (n : ℕ) (ω : Circle × ℂ) (r a e δ : ℝ) : Prop :=
  let Y := sites ω (prior f r a e)
  ∀ P Q : Finset Sweep.Site, P ⊆ sites ω (seam f r e) →
    P ⊆ Plane.layer n \ Y → Q ⊆ Plane.layer n \ Y →
    (∀ i ∈ P, ∀ j ∈ Q, a/8*r ≤ ‖position ω i - position ω j‖) →
      info (Plane.record n) Y P Q ≤ δ

def Narrow (f : Curve) (U : Ultrafilter ℕ) (R : ℕ → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1/8 → ∀ δ > (0:ℝ),
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ᶠ i in U, ∀ᵐ ω ∂Sweep.law, ∀ᶠ n in atTop,
      Test f n ω (R i) a e δ

end Slit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
