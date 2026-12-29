module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Time
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The positive heat estimates give strong continuity of the
physical spatial shifts and fix every stationary vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Physical

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Light.Plane (nested_le Hilbert toWhole time count)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "hV" => nested_le U hW
local notation "H" => Hilbert hν hV ht
local notation "J" => toWhole hν hW ht
local notation "τ" => time hν hV ht

theorem shift_estimate (y : ℂ) {s : ℝ} (hs : 0 < s) (x : H) :
    ‖τ ((s:ℂ)*Complex.I) x - shift hν hW ht y (τ ((s:ℂ)*Complex.I) x)‖ ≤
      1048576 * ‖y‖ / s * ‖x‖ := by
  let D := Position.displacement hν U t y
  let S := Ray.smooth hν U (count t s)
  rw [← (J).norm_map, map_sub,embed_shift hν hW ht,embed_heat hν hW ht hs]
  change ‖S (J x) - D (S (J x))‖ ≤ _
  have h := ((1-D)*S).le_of_opNorm_le (Position.displacement_bound hν ht y hs) (J x)
  simpa only [mul_apply_eq_comp,sub_apply,one_apply_eq_self,LinearIsometry.norm_map] using h

/-- The spatial translations are strongly continuous at zero. -/
theorem shift_strong (x : H) : ContinuousAt (fun y : ℂ => shift hν hW ht y x) 0 := by
  change Tendsto (fun y : ℂ => shift hν hW ht y x) (𝓝 0) (𝓝 (shift hν hW ht 0 x))
  rw [shift_zero hν hW ht,one_apply_eq_self]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hnear : ∀ᶠ s : ℝ in 𝓝[>] 0, ‖τ ((s:ℂ)*Complex.I) x-x‖ < ε/4 := by
    simpa only [dist_eq_norm] using
      (Metric.tendsto_nhds.mp (Ray.time_limit hν hV ht x) (ε/4) (by positivity))
  have hpositive : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨s,hs,hclose⟩ := (hpositive.and hnear).exists
  let a := τ ((s:ℂ)*Complex.I) x
  have ha : ‖a-x‖ < ε/4 := hclose
  have hsmall : Tendsto (fun y : ℂ => 1048576 * ‖y‖ / s * ‖x‖) (𝓝 0) (𝓝 0) := by
    have hn := (continuous_norm.continuousAt (x := (0:ℂ))).tendsto
    simpa only [norm_zero,mul_zero,zero_div,zero_mul] using
      (((hn.const_mul (1048576:ℝ)).div_const s).mul_const ‖x‖)
  filter_upwards [hsmall.eventually (gt_mem_nhds (half_pos hε))] with y hy
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  let F := shift hν hW ht y
  change ‖F x-x‖ < ε
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (F x) (F a) x
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (F a) a x
  have hc : ‖F x-F a‖ ≤ ‖x-a‖ := by
    rw [← map_sub]
    exact shift_contract hν hW ht y (x-a)
  have he : ‖a-F a‖ ≤ 1048576 * ‖y‖ / s * ‖x‖ := shift_estimate hν hW ht y hs x
  rw [norm_sub_rev x a] at hc
  rw [norm_sub_rev a (F a)] at he
  change 1048576 * ‖y‖ / s * ‖x‖ < ε/2 at hy
  linarith only [h₁,h₂,hc,he,ha,hy]

/-- A vector fixed at all real times is fixed by every physical shift. -/
theorem shift_fix (x : H) (hx : ∀ s : ℝ, τ s x = x) (y : ℂ) :
    shift hν hW ht y x = x := by
  have hlim : Tendsto (fun s : ℝ => 1048576 * ‖y‖ / s * ‖x‖) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℝ => 1048576 * ‖y‖) atTop (𝓝 (1048576 * ‖y‖)) :=
      tendsto_const_nhds
    simpa only [zero_mul,id_eq] using (hc.div_atTop tendsto_id).mul_const ‖x‖
  have hz : ‖x - shift hν hW ht y x‖ ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    have hf : τ ((s:ℂ)*Complex.I) x = x :=
      Ray.time_fix hν hV ht hx (by simpa using hs.le)
    simpa only [hf] using shift_estimate hν hW ht y hs x
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hz)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Physical
end
