module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Net
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Covariance

/-! Covariance of the observation generators implies covariance of
the spatial von Neumann net on open sets. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Physical

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Light.Plane (nested nested_le Hilbert InRect observe localNet localNet_le)
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane)
open UniqueCFT.Modular.Table (translation)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "H" => Hilbert hν (nested_le U hW) ht
local notation "M" => localNet hν (nested_le U hW) ht

private theorem plane_neg (y : ℂ) : -(plane y) = plane (-y) := by
  simp [UniqueCFT.Geometry.Pulse.plane]

theorem spatial_of_observations (T : Translation H)
    (hp : ∀ y : ℂ, T.op (plane y) = shift hν hW ht y)
    (h : ∀ y D, IsOpen D → ∀ P X, InRect (nested U W) t ((·+y) ⁻¹' D) P →
      Light.Wave.On (nested U W) P X →
      shift hν hW ht y * observe hν (nested_le U hW) ht X * shift hν hW ht (-y) ∈ M D) :
    Lower.Surface.Spatial T M := by
  have hle (y : ℂ) (D : Set ℂ) (hD : IsOpen D) :
      conjugate (translation T (plane y)) (M ((·+y) ⁻¹' D)) ≤ M D := by
    apply conjugate_le.mpr
    apply (localNet_le hν (nested_le U hW) ht).mpr
    intro P X hP hX
    apply mem_conjugate.mpr
    change T.op (plane y) * observe hν (nested_le U hW) ht X * T.op (-(plane y)) ∈ M D
    rw [plane_neg,hp y,hp (-y)]
    exact h y D hD P X hP hX
  intro y D hD
  refine le_antisymm (hle y D hD) ?_
  let E : Set ℂ := (·+y) ⁻¹' D
  have hE : IsOpen E := hD.preimage (continuous_id.add continuous_const)
  have he : ((· + -y) ⁻¹' E) = D := by
    ext z
    change z + -y + y ∈ D ↔ z ∈ D
    rw [add_assoc,neg_add_cancel,add_zero]
  have hinv : (translation T (plane (-y)))⁻¹ = translation T (plane y) := by
    ext z
    change T.op (-(plane (-y))) z = T.op (plane y) z
    rw [← plane_neg y,neg_neg]
  have hrev := hle (-y) E hE
  rw [he] at hrev
  simpa only [hinv] using conjugate_le.mp hrev

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Physical
end
