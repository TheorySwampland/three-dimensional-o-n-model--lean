module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Map
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recover each finite wave coordinate from a whole-plane integral -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit data block layer sample block_mono)
open Equator.Plane.Bridge (Row Config hit)
open NonGaussian (betaChi)
open Light.Plane

variable {ν : ProbabilityMeasure Config}

def trimRow (ν : ProbabilityMeasure Config) (p : Index) (q : Row (Patch.total p)) :
    Row (selected ν p) := Wave.restrictBits (selected_subset ν p) q

def report (ν : ProbabilityMeasure Config) (p : Index) (q : Row (Patch.total p)) : ℝ :=
  ‖atom ν (trimRow ν p q)‖⁻¹ * ‖sampleAtom p (trimRow ν p q)‖⁻¹ *
    Real.sqrt (UniqueCFT.Entropy.weight (data (sample p.2.1)) q)

theorem report_nonneg (ν : ProbabilityMeasure Config) (p : Index)
    (q : Row (Patch.total p)) : 0 ≤ report ν p q := by
  unfold report
  positivity

def readPlane (ν : ProbabilityMeasure Config) (p : Index) :
    Lp ℂ 2 ν.toMeasure →L[ℂ] Wave.Layer p :=
  (restrict ν p).comp (lpMeas ℂ ℂ Recovery.Plane.face 2 ν.toMeasure).orthogonalProjectionOnto

theorem readPlane_bound (p : Index) (g : Lp ℂ 2 ν.toMeasure) :
    ‖readPlane ν p g‖ ≤ ‖g‖ :=
  (((restrict ν p).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (restrict_bound ν p))).trans
      (Submodule.norm_orthogonalProjectionOnto_apply_le _ _)

theorem sample_coord {s : Finset Bit} (p : Index) (hs : s ⊆ Patch.total p)
    (x : Row s) (q : Row (Patch.total p)) :
    sampleAtom p x q = if Wave.restrictBits hs q = x then Wave.state.val p q else 0 := by
  rw [sampleAtom,dite_eq_left hs]

set_option maxHeartbeats 450000 in
theorem readPlane_coord (p : Index) (g : Lp ℂ 2 ν.toMeasure) (q : Row (Patch.total p)) :
    readPlane ν p g q = (report ν p q : ℂ) * ∫ σ in hit (trimRow ν p q), g σ ∂ν.toMeasure := by
  let z := trimRow ν p q
  rw [readPlane,restrict,align,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,frame_apply]
  let L : Wave.Layer p →ₗ[ℂ] ℂ := PiLp.projₗ 2 _ q
  change L (∑ x, _) = _
  rw [map_sum,Finset.sum_eq_single z]
  · rw [frame_coeff,direction,inner_smul_left,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    have he : inner ℂ (atom ν z).val g = ∫ σ in hit z, g σ ∂ν.toMeasure :=
      L2.inner_indicatorConstLp_one (Equator.Plane.Bridge.measurable_hit z) (measure_ne_top _ _) g
    rw [he,map_smul,direction,map_smul]
    change _ * (_ * sampleAtom p z q) = _
    rw [sample_coord p (selected_subset ν p),ite_eq_left (show Wave.restrictBits (selected_subset ν p) q = z from rfl)]
    change _ * (_ * (Real.sqrt (UniqueCFT.Entropy.weight (data (sample p.2.1)) q) : ℂ)) = _
    simp only [report,z,Complex.ofReal_mul,Complex.ofReal_inv,map_inv₀,Complex.conj_ofReal]
    ring
  · intro x _ hx
    rw [map_smul,direction,map_smul]
    rw [show L (sampleAtom p x) = sampleAtom p x q from rfl]
    rw [sample_coord p (selected_subset ν p),ite_eq_right (show Wave.restrictBits (selected_subset ν p) q ≠ x from Ne.symm hx),smul_zero,smul_zero]
  · simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
