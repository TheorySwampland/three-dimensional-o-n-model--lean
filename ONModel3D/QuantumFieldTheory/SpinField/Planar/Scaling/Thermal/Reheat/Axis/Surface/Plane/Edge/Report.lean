module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Align
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Ratio
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recover finite wave coordinates from a conditional integral at
the current temperature. The comparison constants are bounded by
the common upper endpoint of the temperature band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (Bit data block layer block_mono)
open Equator.Plane.Bridge (Config Row hit)
open Length (Band)
open NonGaussian (betaChi)
open UniqueCFT.Entropy
open scoped Topology InnerProductSpace

open Light.Edge (cost flip trim_inverse weight_compare ratio_root cost_ge)
open Light.Plane (atom align frame_apply frame_coeff direction norm_atom)
open Equator.Plane (place)
open Equator.Plane.Weight (Comparison factor)

variable (β : Band)
local notation "ρ" => (XY.freeState β)
local notation "μ" => ProbabilityMeasure.toMeasure (XY.freeState β)

theorem comparison {ν : ProbabilityMeasure Config} {x : Site} (h : Comparison ν x β) :
    Comparison ν x betaChi := by
  intro t A B hA hB hm
  apply (h t A B hA hB hm).trans
  refine mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))) measureReal_nonneg
  unfold factor
  rw [abs_of_pos (positive β)]
  exact mul_le_mul_of_nonneg_left (β.property.2.trans (le_abs_self _)) (by positivity)

theorem infinite_compare (x : Site) : Comparison ρ x betaChi :=
  comparison β (Equator.Plane.Weight.infinite (XY.freeState_free (positive β).le) x)

theorem norm_sampleAtom (p : Index) {s : Finset Bit} (hs : s ⊆ Patch.total p) (x : Row s) :
    ‖sampleAtom β p x‖ = Real.sqrt (UniqueCFT.Entropy.weight (data (sample β p.2.1)) x) := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),sampleAtom_self β p hs,
    RCLike.re_eq_complex_re,Complex.ofReal_re]

def trimRow (p : Index) (q : Row (Patch.total p)) :
    Row (selected β p) := Wave.restrictBits (selected_subset β p) q

def report (p : Index) (q : Row (Patch.total p)) : ℝ :=
  ‖atom ρ (trimRow β p q)‖⁻¹ * ‖sampleAtom β p (trimRow β p q)‖⁻¹ *
    Real.sqrt (UniqueCFT.Entropy.weight (data (sample β p.2.1)) q)

theorem report_nonneg (p : Index)
    (q : Row (Patch.total p)) : 0 ≤ report β p q := by
  unfold report
  positivity

def readPlane (p : Index) :
    Lp ℂ 2 μ →L[ℂ] Wave.Layer p :=
  (restrict β p).comp (lpMeas ℂ ℂ Recovery.Plane.face 2 μ).orthogonalProjectionOnto

theorem readPlane_bound (p : Index) (g : Lp ℂ 2 μ) :
    ‖readPlane β p g‖ ≤ ‖g‖ :=
  (((restrict β p).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (restrict_bound β p))).trans
      (Submodule.norm_orthogonalProjectionOnto_apply_le _ _)

theorem sample_coord {s : Finset Bit} (p : Index) (hs : s ⊆ Patch.total p)
    (x : Row s) (q : Row (Patch.total p)) :
    sampleAtom β p x q = if Wave.restrictBits hs q = x then Wave.full (data (sample β p.2.1)) (Patch.total p) q else 0 := by
  rw [sampleAtom,dite_eq_left hs]

set_option maxHeartbeats 450000 in
theorem readPlane_coord (p : Index) (g : Lp ℂ 2 μ) (q : Row (Patch.total p)) :
    readPlane β p g q = (report β p q : ℂ) * ∫ σ in hit (trimRow β p q), g σ ∂μ := by
  let z := trimRow β p q
  rw [readPlane,restrict,align,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,frame_apply]
  let L : Wave.Layer p →ₗ[ℂ] ℂ := PiLp.projₗ 2 _ q
  change L (∑ x, _) = _
  rw [map_sum,Finset.sum_eq_single z]
  · rw [frame_coeff,direction,inner_smul_left,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    have he : inner ℂ (atom ρ z).val g = ∫ σ in hit z, g σ ∂μ :=
      L2.inner_indicatorConstLp_one (Equator.Plane.Bridge.measurable_hit z) (measure_ne_top _ _) g
    rw [he,map_smul,direction,map_smul]
    change _ * (_ * sampleAtom β p z q) = _
    rw [sample_coord β p (selected_subset β p),ite_eq_left (show Wave.restrictBits (selected_subset β p) q = z from rfl)]
    change _ * (_ * (Real.sqrt (UniqueCFT.Entropy.weight (data (sample β p.2.1)) q) : ℂ)) = _
    simp only [report,z,Complex.ofReal_mul,Complex.ofReal_inv,map_inv₀,Complex.conj_ofReal]
    ring
  · intro x _ hx
    rw [map_smul,direction,map_smul]
    rw [show L (sampleAtom β p x) = sampleAtom β p x q from rfl]
    rw [sample_coord β p (selected_subset β p),ite_eq_right (show Wave.restrictBits (selected_subset β p) q ≠ x from Ne.symm hx),smul_zero,smul_zero]
  · simp

theorem report_compare {i : Bit} (p : Index)
    (hi : i ∈ Patch.total p) (q : Row (Patch.total p)) :
    report β p q ≤ cost i ^ 3 * report β p (flip hi q) := by
  have hc : Comparison (sample β p.2.1) (place i.1) betaChi :=
    comparison β (Equator.Plane.Weight.cube β
      (Equator.Plane.Weight.member.mpr (Equator.Plane.mem_block.mp hi).1))
  have h₁ := trim_inverse (infinite_compare β _) (selected_subset β p) hi q
  have h₂ := trim_inverse hc (selected_subset β p) hi q
  have h₃ := ratio_root (weight_nonneg _ _) (cost_ge i) (weight_compare hc hi q)
  have h₀ := zero_le_one.trans (cost_ge i)
  simp only [report,norm_atom,norm_sampleAtom β p (selected_subset β p),trimRow]
  refine (mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity)) h₃
    (by positivity) (by positivity)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge
end
