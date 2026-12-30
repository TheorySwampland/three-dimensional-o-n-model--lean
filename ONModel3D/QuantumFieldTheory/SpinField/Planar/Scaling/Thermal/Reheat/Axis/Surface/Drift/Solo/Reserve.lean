module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Reserve.Slope
import Mathlib.Tactic.Linarith
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Reserve.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Reserve

/-! Averaging the retained aperture gives an integrable lower envelope for the thermal slope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo.Reserve

section

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Solo Equator.Loop.Time.Solo.Reserve
open MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.WingMotion
open UniqueCFT.Entropy.Sweep.Shoulder

variable {β p x : ℝ}

open Potential.Power (law probability)

private def openingBound (τ : Length.Band) (x t : ℝ) : ℝ :=
  2*straightLog (Surface.entropy τ) t + pairLog (Surface.entropy τ) t + exp x * pairLog (Surface.entropy τ) t +
    4*(8*(|siteBound|+1)*exp t^2)

private theorem compare (hI : Input) (τ : Length.Band) (hx : exp x ≤ 1/16)
    (hz : β ∈ Ioc (0:ℝ) 1) (t : ℝ) :
    signal (Surface.entropy τ) (retain (exp x*β)) t - pairLog (Surface.entropy τ) t -
      exp x * pairLog (Surface.entropy τ) t - 4 * error (Surface.entropy τ) (exp x*β) t ≤
      freeSlope (Surface.entropy τ) (exp x*β) t := by
  have hb : exp x*β ∈ Ioc (0:ℝ) (1/16) :=
    ⟨mul_pos (exp_pos _) hz.1,(mul_le_of_le_one_right (exp_pos _).le hz.2).trans hx⟩
  obtain ⟨_,_,h⟩ := Drift.Bound.pair_at hI τ
  rw [retained _ hb.1]
  refine le_trans ?_ (Drift.Solo.lower hI τ hb t)
  exact sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (exp_pos x).le hz.2) (h t).1) _) le_rfl

private theorem bound_at (hI : Input) (τ : Length.Band) (hx : exp x ≤ 1/16)
    (t : ℝ) {z : ℝ} (hz : z ∈ Ioc 0 1) :
    |freeSlope (Surface.entropy τ) (exp x*z) t| ≤ openingBound τ x t := by
  have hs := Surface.strip τ
  have he := exp_pos x
  obtain ⟨_,_,h⟩ := Drift.Bound.pair_at hI τ
  let E := 8*(|siteBound|+1)*exp t^2
  let P := pairLog (Surface.entropy τ) t
  have hP : 0 ≤ P := (h t).1
  let U := 2*straightLog (Surface.entropy τ) t
  have hU : 0 ≤ U := mul_nonneg zero_le_two (hs.straight_nonneg _)
  have hb : exp x*z ∈ Ioc (0:ℝ) (1/16) :=
    ⟨mul_pos he hz.1,(mul_le_of_le_one_right he.le hz.2).trans hx⟩
  have hn : 0 ≤ signal (Surface.entropy τ) (retain (exp x*z)) t := by
    apply Profile.nonneg hs
    intro θ _
    unfold retain
    split <;> norm_num
  have herr : error (Surface.entropy τ) (exp x*z) t ≤ E :=
    (le_abs_self _).trans (abs_soloError hs (exp t) (hb.2.trans (by norm_num)))
  exact enclosure hU hP (mul_nonneg he.le hP) (by positivity)
    hn herr (compare hI τ hx hz t) (Drift.Solo.upper hI τ hb t)

theorem slope_integrable (hI : Input) (τ : Length.Band) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (t : ℝ) :
    Integrable (fun z => freeSlope (Surface.entropy τ) (exp x*z) t) (Potential.Power.law p) := by
  let _ := probability hp
  have hm : Measurable (fun z : ℝ => (exp x*z,t)) :=
    (measurable_id.const_mul (exp x)).prodMk measurable_const
  refine (integrable_const (openingBound τ x t)).mono' ?_ ?_
  · exact ((measurable_slope hI τ).comp hm).aestronglyMeasurable
  filter_upwards [Potential.Power.support p] with z hz
  exact (Real.norm_eq_abs _).trans_le (bound_at hI τ hx t hz)

theorem lower_mix (hI : Input) (τ : Length.Band) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (t : ℝ) :
    mix p (fun b => signal (Surface.entropy τ) (retain b) t) x - pairLog (Surface.entropy τ) t -
      exp x * pairLog (Surface.entropy τ) t - 4 * mix p (fun b => error (Surface.entropy τ) b t) x ≤
        mix p (fun b => freeSlope (Surface.entropy τ) b t) x := by
  let _ := probability hp
  have hi := (Exchange.signal_mix (Surface.strip τ) hp (hx.trans (by norm_num))
    (f := retain) (retain_measurable measurable_fst measurable_snd)
    (fun _ hb _ ht => retain_bound hb ht) t).1
  have hj : Integrable (fun z => error (Surface.entropy τ) (exp x*z) t) (Potential.Power.law p) := by
    simpa only [mul_one] using error_integrable hI τ hp hx t (a := 1) ⟨zero_lt_one,le_rfl⟩
  have h₁ := integrable_const (μ := Potential.Power.law p) (pairLog (Surface.entropy τ) t)
  have h₂ := integrable_const (μ := Potential.Power.law p) (exp x * pairLog (Surface.entropy τ) t)
  have h₃ := hj.const_mul 4
  have he := integral_mono_ae (((hi.sub h₁).sub h₂).sub h₃) (slope_integrable hI τ hp hx t)
    ((Potential.Power.support p).mono fun _ hz => compare hI τ hx hz t)
  rw [integral_sub' ((hi.sub h₁).sub h₂) h₃,integral_sub' (hi.sub h₁) h₂,
    integral_sub' hi h₁,integral_const,integral_const,probReal_univ,one_smul,one_smul,
    integral_const_mul] at he
  exact he

end

section

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Solo Equator.Loop.Time.Solo.Reserve
open MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.WingMotion
open UniqueCFT.Entropy.Sweep.Shoulder

variable {β p x : ℝ}

open UniqueCFT.Selection.WingMotion (charge_nonneg)

theorem keep (_hI : Input) (τ : Length.Band) (hp : 0 < p) (hx : exp x ≤ 1) (t : ℝ) :
    signal (Surface.entropy τ) (q p (exp x)) t ≤ mix p (fun b => signal (Surface.entropy τ) (retain b) t) x := by
  have hs := Surface.strip τ
  obtain ⟨_,hi,he⟩ := Exchange.signal_mix hs hp hx (f := retain)
    (retain_measurable measurable_fst measurable_snd) (fun _ hb _ hθ => retain_bound hb hθ) t
  have hj := Profile.integrable hs (f := q p (exp x))
    (q_measurable measurable_const measurable_const measurable_id)
    (fun _ hθ => q_bound p (exp_pos x) hθ) t
  rw [he,signal]
  refine setIntegral_mono_on hj hi measurableSet_Ioo fun θ hθ => ?_
  exact mul_le_mul_of_nonneg_right (Weight.retain_le hp (exp_pos x) hθ.1)
    (mul_nonneg zero_le_two (charge_nonneg hs (exp_pos t)
      ⟨hθ.1,hθ.2.trans_le (half_le_self pi_pos.le)⟩))

theorem radius (hI : Input) (τ : Length.Band) (hp : 0 < p) (hx : exp x ≤ 1/16) (t : ℝ) :
    signal (Surface.entropy τ) (q p (exp x)) t - pairLog (Surface.entropy τ) t -
      exp x * pairLog (Surface.entropy τ) t - 4 * mix p (fun b => error (Surface.entropy τ) b t) x ≤
        mix p (fun b => freeSlope (Surface.entropy τ) b t) x := by
  refine le_trans ?_ (lower_mix hI τ hp hx t)
  exact sub_le_sub (sub_le_sub (sub_le_sub (keep hI τ hp (hx.trans (by norm_num)) t)
    le_rfl) le_rfl) le_rfl

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo.Reserve
end
