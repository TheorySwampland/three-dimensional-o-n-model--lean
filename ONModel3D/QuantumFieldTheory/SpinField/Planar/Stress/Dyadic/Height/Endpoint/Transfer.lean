module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Distance.Report

/-! # Passing the information budget to a local record

For each profile one may use the better of a deletion comparison and
two boundary comparisons. The spin window can be chosen separately
for every surviving row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Endpoint

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ProbabilityTheory ENNReal

open Distance (Family Profile Budget)

variable {I K : Type} [Fintype I] [Fintype K]

def cost (ν : Grid.Law) (r : ℕ) (e : Option K ≃ I) (X : Family I) (Y : Family K)
    (B : Finset Site) (x : Profile) : ℝ≥0∞ :=
  min (2 * deletion ν e (X.signal_measurable x) (Y.signal_measurable x) B)
    (4 * (boundary ν r (X.signal_measurable x) B + boundary ν r (Y.signal_measurable x) B))

theorem loss_le (ν : Grid.Law) (r : ℕ) (e : Option K ≃ I) (X : Family I) (Y : Family K)
    (j : K) (b : Axis) (x : Profile) {B : Finset Site}
    (he : ∀ c, X.signal x (e (some j),c) = Y.signal x (j,c))
    (hh : ∀ c, X.velocity x (e (some j)) b c = Y.velocity x j b c)
    (hs : ∀ c, DependsOn (Y.signal x (j,c)) (B : Set Site))
    (hv : ∀ c, DependsOn (Y.velocity x j b c) (B : Set Site)) :
    Distance.loss ν r e X Y j b x ≤ cost ν r e X Y B x := by
  have hs' (c) : DependsOn (X.signal x (e (some j),c)) (B : Set Site) := by
    rw [he c]
    exact hs c
  have hv' (c) : DependsOn (X.velocity x (e (some j)) b c) (B : Set Site) := by
    rw [hh c]
    exact hv c
  have h₀ := deletion_le ν e (X.signal_measurable x) (X.velocity_measurable x)
    (Y.signal_measurable x) (Y.velocity_measurable x) j b he hh hs hv
  have h₁ := boundary_le ν r (X.signal_measurable x) (X.velocity_measurable x)
    (e (some j)) b hs' hv'
  have h₂ := boundary_le ν r (Y.signal_measurable x) (Y.velocity_measurable x) j b hs hv
  exact min_le_min (mul_le_mul_of_nonneg_left h₀ bot_le)
    (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) bot_le)

theorem budget (ν : Grid.Law) (r : ℕ) (e : Option K ≃ I) (X : Family I) (Y : Family K)
    (j : K) (b : Axis) {B : Finset Site}
    (he : ∀ x c, X.signal x (e (some j),c) = Y.signal x (j,c))
    (hh : ∀ x c, X.velocity x (e (some j)) b c = Y.velocity x j b c)
    (hs : ∀ x c, DependsOn (Y.signal x (j,c)) (B : Set Site))
    (hv : ∀ x c, DependsOn (Y.velocity x j b c) (B : Set Site))
    {k : ℕ} {D d : ℝ} (h : Budget k D (cost ν r e X Y B) d) :
    Budget k D (Distance.loss ν r e X Y j b) d :=
  h.mono fun x => loss_le ν r e X Y j b x (he x) (hh x) (hs x) (hv x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Endpoint
end
