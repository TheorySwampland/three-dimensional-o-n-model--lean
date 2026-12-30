module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Physical.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Translation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Translation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The physical spacetime translations are strongly continuous.
Every time-fixed vector is fixed under every spatial displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Physical

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open UniqueCFT.Geometry
open Wedge (Point)
open Recovery.Plane.Cone.Physical (time_zero_point position_zero_point
  time_add_point position_add_point)

open Light.Plane (nested nested_le count)

variable (b : ℕ → Band) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

variable {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "H" => Hilbert b (nested_le U hW) ht
local notation "J" => toWhole b hW ht
local notation "τ" => time b (nested_le U hW) ht
local notation "Ω" => origin b (nested_le U hW) ht
local notation "V∞" => nested U W
local notation "hV" => nested_le U hW

theorem shift_estimate (y : ℂ) {s : ℝ} (hs : 0 < s) (x : H) :
    ‖τ ((s:ℂ)*Complex.I) x - shift b hW ht y (τ ((s:ℂ)*Complex.I) x)‖ ≤
      1048576 * ‖y‖ / s * ‖x‖ := by
  let D := Position.displacement b U t y
  let S := Ray.smooth b U (count t s)
  rw [← (J).norm_map, map_sub,embed_shift b hW ht,embed_heat b hW ht hs]
  change ‖S (J x) - D (S (J x))‖ ≤ _
  have h := ((1-D)*S).le_of_opNorm_le (Position.displacement_bound b ht y hs) (J x)
  simpa only [mul_apply_eq_comp,sub_apply,one_apply_eq_self,LinearIsometry.norm_map] using h

/-- The spatial translations are strongly continuous at zero. -/
theorem shift_strong (x : H) : ContinuousAt (fun y : ℂ => shift b hW ht y x) 0 := by
  change Tendsto (fun y : ℂ => shift b hW ht y x) (𝓝 0) (𝓝 (shift b hW ht 0 x))
  rw [shift_zero b hW ht,one_apply_eq_self]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hnear : ∀ᶠ s : ℝ in 𝓝[>] 0, ‖τ ((s:ℂ)*Complex.I) x-x‖ < ε/4 := by
    simpa only [dist_eq_norm] using
      (Metric.tendsto_nhds.mp (Ray.time_limit b hV ht x) (ε/4) (by positivity))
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
  let F := shift b hW ht y
  change ‖F x-x‖ < ε
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (F x) (F a) x
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (F a) a x
  have hc : ‖F x-F a‖ ≤ ‖x-a‖ := by
    rw [← map_sub]
    exact shift_contract b hW ht y (x-a)
  have he : ‖a-F a‖ ≤ 1048576 * ‖y‖ / s * ‖x‖ := shift_estimate b hW ht y hs x
  rw [norm_sub_rev x a] at hc
  rw [norm_sub_rev a (F a)] at he
  change 1048576 * ‖y‖ / s * ‖x‖ < ε/2 at hy
  linarith only [h₁,h₂,hc,he,ha,hy]

/-- A vector fixed at all real times is fixed by every physical shift. -/
theorem shift_fix (x : H) (hx : ∀ s : ℝ, τ s x = x) (y : ℂ) :
    shift b hW ht y x = x := by
  have hlim : Tendsto (fun s : ℝ => 1048576 * ‖y‖ / s * ‖x‖) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℝ => 1048576 * ‖y‖) atTop (𝓝 (1048576 * ‖y‖)) :=
      tendsto_const_nhds
    simpa only [zero_mul,id_eq] using (hc.div_atTop tendsto_id).mul_const ‖x‖
  have hz : ‖x - shift b hW ht y x‖ ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    have hf : τ ((s:ℂ)*Complex.I) x = x :=
      Ray.time_fix b hV ht hx (by simpa using hs.le)
    simpa only [hf] using shift_estimate b hW ht y hs x
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hz)).symm
private theorem real_time_iso (s : ℝ) : Isometry (τ (s:ℂ)) := by
  have hnorm (r : ℝ) (x : H) : ‖τ (r:ℂ) x‖ ≤ ‖x‖ := by
    exact ((τ (r:ℂ)).le_of_opNorm_le (time_norm b hV ht (by simp)) x).trans_eq
      (one_mul _)
  have hinv : τ ((-s:ℝ):ℂ)*τ (s:ℂ) = 1 := by
    rw [← time_add b hV ht (by simp) (by simp),← Complex.ofReal_add,
      neg_add_cancel,Complex.ofReal_zero,time_zero]
  have h (x : H) : ‖τ (s:ℂ) x‖ = ‖x‖ := by
    apply le_antisymm (hnorm s x)
    have hb := hnorm (-s) (τ (s:ℂ) x)
    change ‖(τ ((-s:ℝ):ℂ)*τ (s:ℂ)) x‖ ≤ ‖τ (s:ℂ) x‖ at hb
    simpa only [hinv,one_apply_eq_self] using hb
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm,dist_eq_norm,← map_sub,h]

/-- The spacetime translation on the same physical space as time and heat. -/
def translation : Wedge.Translation H where
  op p := shift b hW ht (Pulse.position p) * τ (Pulse.time p)
  zero := by
    rw [position_zero_point,time_zero_point,Complex.ofReal_zero,shift_zero,time_zero,
      one_mul]
  add p q := by
    rw [position_add_point,time_add_point,Complex.ofReal_add,shift_add,
      time_add b hV ht (by simp) (by simp)]
    have h := shift_time b hW ht (Pulse.position q) (z := (Pulse.time p : ℂ)) (by simp)
    simp only [mul_assoc]
    rw [← mul_assoc (shift b hW ht (Pulse.position q)) (τ (Pulse.time p)), h.eq, mul_assoc]
  iso p := by
    exact (shift_iso b hW ht (Pulse.position p)).comp (real_time_iso b hW ht (Pulse.time p))
  strong x := by
    have hp : Tendsto Pulse.position (𝓝 (0:Point)) (𝓝 0) := by
      simpa only [position_zero_point] using Pulse.continuous_position.tendsto (0:Point)
    have ht' : Tendsto (fun p : Point => (Pulse.time p : ℂ)) (𝓝 0)
        (𝓝[{z : ℂ | 0 ≤ z.im}] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun p => by simp⟩
      have hc := Complex.continuous_ofReal.comp Pulse.continuous_time
      simpa only [Function.comp_def,time_zero_point,Complex.ofReal_zero] using hc.tendsto (0:Point)
    have hs : Tendsto (fun p : Point => shift b hW ht (Pulse.position p) x) (𝓝 0) (𝓝 x) := by
      simpa only [Function.comp_def,shift_zero,one_apply_eq_self] using
        (shift_strong b hW ht x).tendsto.comp hp
    have hr : Tendsto (fun p : Point => τ (Pulse.time p) x) (𝓝 0) (𝓝 x) := by
      simpa only [Function.comp_def,time_zero,one_apply_eq_self] using
        ((time_continuous b hV ht x) 0 (by simp)).tendsto.comp ht'
    change Tendsto (fun p : Point => shift b hW ht (Pulse.position p) (τ (Pulse.time p) x))
      (𝓝 0) (𝓝 (shift b hW ht (Pulse.position 0) (τ (Pulse.time 0) x)))
    rw [position_zero_point,time_zero_point,Complex.ofReal_zero,time_zero,
      shift_zero,one_apply_eq_self]
    have h := (tendsto_iff_dist_tendsto_zero.mp hr).add (tendsto_iff_dist_tendsto_zero.mp hs)
    rw [zero_add] at h
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) h)
    have hb := dist_triangle (shift b hW ht (Pulse.position p) (τ (Pulse.time p) x))
      (shift b hW ht (Pulse.position p) x) x
    rw [(shift_iso b hW ht (Pulse.position p)).dist_eq] at hb
    exact hb

theorem translation_slice (s : ℝ) (y : ℂ) :
    (translation b hW ht).op (Lower.Surface.slice s y) = shift b hW ht y * τ s := by
  have hs : Lower.Surface.slice s y = Pulse.atTime s y := by
    simp [Lower.Surface.slice,Pulse.atTime,Pulse.plane,Pulse.timeVector,Wedge.ofSpaceTime,sub_eq_add_neg]
  rw [hs]
  simp only [translation,Pulse.position_atTime,Pulse.time_atTime]

theorem translation_vacuum (p : Point) : (translation b hW ht).op p Ω = Ω := by
  change shift b hW ht (Pulse.position p) (τ (Pulse.time p) Ω) = Ω
  rw [time_origin b hV ht (by simp),shift_origin]

theorem translation_time (s : ℝ) : (translation b hW ht).op (Lower.Surface.slice s 0) = τ s := by
  rw [translation_slice,shift_zero,one_mul]

theorem translation_plane (y : ℂ) : (translation b hW ht).op (Pulse.plane y) = shift b hW ht y := by
  rw [← Lower.Surface.slice_zero,translation_slice,Complex.ofReal_zero,time_zero,mul_one]

theorem zero_energy (x : H) (hx : ∀ s : ℝ, (translation b hW ht).op (Lower.Surface.slice s 0) x = x)
    (y : ℂ) : (translation b hW ht).op (Pulse.plane y) x = x := by
  rw [translation_plane]
  exact shift_fix b hW ht x (fun s => by simpa only [translation_time] using hx s) y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Physical
end
