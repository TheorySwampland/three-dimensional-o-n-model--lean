module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.SmearLimit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Volume.Envelope
public import Mathlib.Analysis.Convolution
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Result

/-! The magnetic pairing of two continuous profiles. The inverse square bound at long records controls coincident cells, and the limit is the double integral against the magnetic profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open Harmonic (Label kernel)
open Harmonic.Limit (Joint value)
open Harmonic.Pair (Mode labels profile kernel_eq profile_pos)
open Harmonic.Spatial (point index unit unit_pos)
open Harmonic.Volume (density major snap snap_norm)
open Long.Profile (Selected)
open scoped Topology
variable {α : Type*} {f : Filter α} {v : α → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {η R : ℝ} {n : ℕ} {a b : Point 2 → ℝ}

/-- The normalised two-point function on the lattice, including the origin. -/
theorem pair_bound (hν : IsFreeBoundaryState betaChi ν) (hη : 0 ≤ η) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, Selected ν η n → ∀ w : Site,
      twoPoint ν w / axial ν (2^n) ≤ 1 + C * ((2:ℝ)^n / max 1 ‖w‖)^2 := by
  obtain ⟨C,hC,h⟩ := Harmonic.Volume.bound hν hη
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [h] with n hn hs w
  by_cases hw : w = 0
  · let X : Point 2 := fun _ => unit n/2
    have hu := unit_pos n
    have hX : ‖X‖ = unit n/2 := by
      rw [pi_norm_const,Real.norm_of_nonneg (by positivity)]
    have hi : index n X = 0 := by
      funext i
      have hf : ⌊(1/2:ℝ)⌋ = 0 := by norm_num
      simp only [index,ConstructiveQFT.Model.Ising3D.ScalingLimit.translationSite,X,Pi.zero_apply]
      rw [div_right_comm,div_self hu.ne',hf]
    have hb := hn hs X (fun h0 => by rw [h0,norm_zero] at hX; linarith only [hX,hu])
    rw [density,hi,hX] at hb
    rw [hw,norm_zero,max_eq_left zero_le_one,div_one]
    refine ((le_abs_self _).trans hb).trans_eq ?_
    rw [show unit n = ((2:ℝ)^n)⁻¹ from rfl]
    field_simp
    ring
  · have hw' : 1 ≤ ‖w‖ := by
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
      refine le_trans ?_ (norm_le_pi_norm w i)
      rw [Int.norm_eq_abs]
      exact_mod_cast Int.one_le_abs hi
    have hb := hn hs (point n w) (fun h0 => by
      have := snap_norm n w
      rw [h0,norm_zero,eq_comm,div_eq_zero_iff] at this
      rcases this with h | h
      · linarith only [h,hw']
      · exact (by positivity : (2:ℝ)^n ≠ 0) h)
    rw [density,index_point,snap_norm] at hb
    rw [max_eq_right hw']
    refine ((le_abs_self _).trans hb).trans ?_
    have he : C/(‖w‖/2^n)^2 = C*((2:ℝ)^n/‖w‖)^2 := by field_simp
    rw [he]
    nlinarith only [hC,sq_nonneg ((2:ℝ)^n/‖w‖)]

/-- In physical coordinates the cells of two distinct points obey an inverse square bound. -/
theorem pair_cells {C : ℝ} (hC : 0 < C) (h : ∀ w : Site, twoPoint ν w / axial ν (2^n) ≤
      1 + C * ((2:ℝ)^n / max 1 ‖w‖)^2) {X Y : Point 2} (hX : X ≠ Y) :
    twoPoint ν (index n X-index n Y) / axial ν (2^n) ≤ major (9*C) (X-Y) := by
  refine (h _).trans (add_le_add le_rfl ?_)
  let w := index n X-index n Y
  have hp : 0 < ‖X-Y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hX)
  have hd : ‖X-Y‖ ≤ 3 * (max 1 ‖w‖ / 2^n) := by
    have h₁ := snap n X
    have h₂ := snap n Y
    have h₃ : X-Y = point n w - ((point n (index n X)-X) - (point n (index n Y)-Y)) := by
      rw [show point n w = point n (index n X) - point n (index n Y) from Harmonic.Spatial.point_sub ..]
      abel
    rw [h₃]
    refine (norm_sub_le _ _).trans ?_
    have h₄ := norm_sub_le (point n (index n X)-X) (point n (index n Y)-Y)
    have h₅ : unit n ≤ max 1 ‖w‖/2^n := by
      rw [show unit n = ((2:ℝ)^n)⁻¹ from rfl,← one_div]
      exact div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
    have h₆ : ‖point n w‖ ≤ max 1 ‖w‖/2^n := by
      rw [snap_norm]
      exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
    linarith only [h₁,h₂,h₄,h₅,h₆]
  have hm : 0 < max 1 ‖w‖ := lt_max_of_lt_left one_pos
  have hr : (2:ℝ)^n / max 1 ‖w‖ ≤ 3/‖X-Y‖ := by
    rw [div_le_div_iff₀ hm hp]
    have := mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ) ≤ 2^n)
    calc (2:ℝ)^n*‖X-Y‖ ≤ 2^n*(3*(max 1 ‖w‖/2^n)) := this
      _ = 3*max 1 ‖w‖ := by field_simp
  calc C*((2:ℝ)^n/max 1 ‖w‖)^2 ≤ C*(3/‖X-Y‖)^2 := by gcongr
    _ = 9*C/‖X-Y‖^2 := by ring

/-- The inverse square envelope is integrable on bounded pairs. -/
theorem integrable_pair (C R : ℝ) :
    IntegrableOn (fun X : Fin 2 → Point 2 => major C (X 0-X 1)) (Metric.closedBall 0 R) := by
  let E := Metric.closedBall (0 : Point 2) R
  let D := Metric.ball (0 : Point 2) (2*|R|+1)
  have h₁ : Integrable (D.indicator (major C)) :=
    (Harmonic.Volume.integrable_major C _).integrable_indicator measurableSet_ball
  have h₂ : Integrable (E.indicator (1 : Point 2 → ℝ)) :=
    (integrableOn_const (measure_closedBall_lt_top.ne)).integrable_indicator Metric.isClosed_closedBall.measurableSet
  have h := Integrable.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) h₂ h₁
  have hq := (volume_preserving_finTwoArrow (Point 2)).integrable_comp_of_integrable h
  refine (hq.integrableOn (s := Metric.closedBall 0 R)).congr_fun (fun X hX => ?_) Metric.isClosed_closedBall.measurableSet
  have hX' := mem_closedBall_zero_iff.mp hX
  have h0 := (norm_le_pi_norm X 0).trans hX'
  have h1 := (norm_le_pi_norm X 1).trans hX'
  have ha := le_abs_self R
  simp only [Function.comp_apply,MeasurableEquiv.finTwoArrow_apply,ContinuousLinearMap.mul_apply']
  rw [indicator_of_mem (show X 1 ∈ E from mem_closedBall_zero_iff.mpr h1),
    indicator_of_mem (show X 0-X 1 ∈ D from mem_ball_zero_iff.mpr (by
      linarith only [norm_sub_le (X 0) (X 1),h0,h1,ha]))]
  exact one_mul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
end
