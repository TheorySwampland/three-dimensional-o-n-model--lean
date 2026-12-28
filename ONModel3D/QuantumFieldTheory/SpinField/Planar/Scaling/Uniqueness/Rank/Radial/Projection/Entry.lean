module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Probe

/-!
# Finite scalar formula for one heat matrix entry

The only point readings besides the two calibration pairs are the
labels at the inverted first word and the original second word.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection

open Critical MeasureTheory Set Module Filter
open NonGaussian (betaChi)
open Thermal
open Thermal.Crossing (Spectrum)
open Selection.Threshold Selection.Threshold.Transport
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Δ : ↥(clusterLaws ν S p) → ℝ}
    {σ : ↥(clusterLaws ν S p) → Spectrum}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (d : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (Δ x) (σ x))
    (x : ↥(clusterLaws ν S p))

open Stress.Insertion.Radial (Raw Word lin energy)
open Stress (magneticExtension)
open Critical.Interaction
open NonGaussian.Harmonic.Pair (axisPoint axis_ne)
open Equator.Rigid (line)
open QFTInfra.Foundation

variable {R : SiteWord → ℝ}

def link (a b : Word) : SiteWord :=
  ⟨a.length+b.length,Fin.append a.label b.label,Fin.append a.outer b.point,a.joint_distinct b⟩

def entry (R : SiteWord → ℝ) (n : ℕ) (a b : Word) : ℝ :=
  let c := shifted n a
  energy (exponent R) a.length (Real.exp (-1)) ^ n *
    ((c.scale (exponent R))⁻¹ * (R (link c b) * unit R ^ (c.length+b.length)))

theorem scale_continuous (a : Word) : Continuous a.scale := by
  unfold Stress.Insertion.Radial.Word.scale
  exact continuous_finsetProd _ fun i _ =>
    (Real.continuous_const_rpow (Stress.Geometry.radius_pos (a.nonzero i)).ne').comp
      (continuous_const.mul continuous_id)

include d in
theorem entry_continuousAt (n : ℕ) (a b : Word) :
    ContinuousAt (fun R => entry R n a b) (sample x.val) := by
  let c := shifted n a
  have hc := exponent_continuousAt d x
  have he : ContinuousAt (fun R => energy (exponent R) a.length (Real.exp (-1))) (sample x.val) :=
    ((Real.continuous_const_rpow (Real.exp_pos _).ne').continuousAt.comp hc).pow _
  have hs := ((scale_continuous c).continuousAt.comp hc).inv₀ (c.scale_pos _).ne'
  exact (he.pow n).mul (hs.mul ((continuous_apply (link c b)).continuousAt.mul
    ((unit_continuousAt d x).pow (c.length+b.length))))

include hν hS hp in
theorem entry_eq (n : ℕ) (a b : Word) :
    entry (sample x.val) n a b = ⟪(step d x ^ n) (atom d x a),atom d x b⟫_ℝ := by
  obtain ⟨_,hx⟩ := (realizes_iff hν hS hp).mp x.property
  have hc := Dose.Sphere.conformal (d x) hν hS hp hx
  let c := shifted n a
  have he : sample x.val (link c b) * (d x).unit.val ^ (c.length+b.length) =
      (d x).K _ (Fin.append c.label b.label) (Fin.append c.outer b.point) :=
    (eq_div_iff (pow_pos (d x).unit.property _).ne').mp
      ((d x).probe_kernel _ (c.joint_distinct b))
  rw [heat_atom hν hS hp d x,real_inner_smul_left]
  simp only [atom,Stress.Insertion.Radial.inner_vector hc,Stress.Insertion.Radial.pairing,
    Stress.Insertion.Radial.spin,Stress.magneticExtension_spin]
  dsimp only [entry]
  rw [exponent_eq d x,unit_eq d x,he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
end
