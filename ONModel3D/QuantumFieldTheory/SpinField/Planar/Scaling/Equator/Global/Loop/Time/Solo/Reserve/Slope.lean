module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Integrable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Weighted.Test
import Mathlib.Tactic.Linarith

/-! Retain the upper angular interval at each opening before averaging
in the radius. The nonnegative straight gap allows the opening in its
linear cost to be replaced by the common endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo.Reserve

open MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.WingMotion
open UniqueCFT.Entropy.Sweep.Shoulder
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {β p x : ℝ}

open Plane (entropy)
open Potential.Power (law probability)

theorem retained (S : Finset Sweep.Site → ℝ) (hb : 0 < β) (t : ℝ) :
    signal S (retain β) t = ∫ θ in Ioo (β/2) (π/2), Inner.fullProfile S (exp t) θ := by
  have he : Ioi (β/2) ∩ Ioo 0 (π/2) = Ioo (β/2) (π/2) := by
    ext θ
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(half_pos hb).trans h.1,h.2⟩⟩
  rw [signal,← he,← Measure.restrict_restrict measurableSet_Ioi,← integral_indicator measurableSet_Ioi]
  exact integral_congr_ae (.of_forall fun θ => by simp [Set.indicator,retain])

private theorem compare (hν : IsFreeBoundaryState betaChi ν) (hx : exp x ≤ 1/16)
    (hz : β ∈ Ioc (0:ℝ) 1) (t : ℝ) :
    signal (entropy ν) (retain (exp x*β)) t - pairLog (entropy ν) t -
      exp x * pairLog (entropy ν) t - 4 * error (entropy ν) (exp x*β) t ≤
      freeSlope (entropy ν) (exp x*β) t := by
  have hb : exp x*β ∈ Ioc (0:ℝ) (1/16) :=
    ⟨mul_pos (exp_pos _) hz.1,(mul_le_of_le_one_right (exp_pos _).le hz.2).trans hx⟩
  obtain ⟨_,_,h⟩ := Bound.pair hν
  rw [retained _ hb.1]
  refine le_trans ?_ (lower hν hb t)
  exact sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (exp_pos x).le hz.2) (h t).1) _) le_rfl

private theorem enclosure {P Q E U Y V d : ℝ} (hu : 0 ≤ U)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (he : 0 ≤ E) (hy : 0 ≤ Y)
    (hd : d ≤ E) (hl : Y - P - Q - 4*d ≤ V) (hv : V ≤ U) :
    |V| ≤ U + P + Q + 4*E :=
  abs_le.mpr ⟨by linarith only [hu,hy,hd,hl],by linarith only [hv,hp,hq,he]⟩

private def ceiling (ν : ProbabilityMeasure (SpinConfiguration 2)) (x t : ℝ) : ℝ :=
  2*straightLog (entropy ν) t + pairLog (entropy ν) t + exp x * pairLog (entropy ν) t +
    4*(8*(|entropy ν {0}|+1)*exp t^2)

private theorem bound_at (hν : IsFreeBoundaryState betaChi ν) (hx : exp x ≤ 1/16)
    (t : ℝ) {z : ℝ} (hz : z ∈ Ioc 0 1) :
    |freeSlope (entropy ν) (exp x*z) t| ≤ ceiling ν x t := by
  have hs := Plane.strip hν
  have he := exp_pos x
  obtain ⟨_,_,h⟩ := Bound.pair hν
  let E := 8*(|entropy ν {0}|+1)*exp t^2
  let P := pairLog (entropy ν) t
  have hP : 0 ≤ P := (h t).1
  let U := 2*straightLog (entropy ν) t
  have hU : 0 ≤ U := mul_nonneg zero_le_two (hs.straight_nonneg _)
  have hb : exp x*z ∈ Ioc (0:ℝ) (1/16) :=
    ⟨mul_pos he hz.1,(mul_le_of_le_one_right he.le hz.2).trans hx⟩
  have hn : 0 ≤ signal (entropy ν) (retain (exp x*z)) t := by
    apply Profile.nonneg hs
    intro θ _
    unfold retain
    split <;> norm_num
  have herr : error (entropy ν) (exp x*z) t ≤ E :=
    (le_abs_self _).trans (abs_soloError hs (exp t) (hb.2.trans (by norm_num)))
  exact enclosure hU hP (mul_nonneg he.le hP) (by positivity)
    hn herr (compare hν hx hz t) (upper hν hb t)

theorem slope_integrable (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (t : ℝ) :
    Integrable (fun z => freeSlope (entropy ν) (exp x*z) t) (law p) := by
  let _ := probability hp
  have hm : Measurable (fun z : ℝ => (exp x*z,t)) :=
    (measurable_id.const_mul (exp x)).prodMk measurable_const
  refine (integrable_const (ceiling ν x t)).mono' ?_ ?_
  · exact ((measurable_slope hν).comp hm).aestronglyMeasurable
  filter_upwards [Potential.Power.support p] with z hz
  exact (Real.norm_eq_abs _).trans_le (bound_at hν hx t hz)

theorem lower_mix (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (t : ℝ) :
    mix p (fun b => signal (entropy ν) (retain b) t) x - pairLog (entropy ν) t -
      exp x * pairLog (entropy ν) t - 4 * mix p (fun b => error (entropy ν) b t) x ≤
        mix p (fun b => freeSlope (entropy ν) b t) x := by
  let _ := probability hp
  have hi := (Exchange.signal_mix (Plane.strip hν) hp (hx.trans (by norm_num))
    (f := retain) (retain_measurable measurable_fst measurable_snd)
    (fun _ hb _ ht => retain_bound hb ht) t).1
  have hj : Integrable (fun z => error (entropy ν) (exp x*z) t) (law p) := by
    simpa only [mul_one] using error_integrable hν hp hx t (a := 1) ⟨zero_lt_one,le_rfl⟩
  have h₁ := integrable_const (μ := law p) (pairLog (entropy ν) t)
  have h₂ := integrable_const (μ := law p) (exp x * pairLog (entropy ν) t)
  have h₃ := hj.const_mul 4
  have he := integral_mono_ae (((hi.sub h₁).sub h₂).sub h₃) (slope_integrable hν hp hx t)
    ((Potential.Power.support p).mono fun _ hz => compare hν hx hz t)
  rw [integral_sub' ((hi.sub h₁).sub h₂) h₃,integral_sub' (hi.sub h₁) h₂,
    integral_sub' hi h₁,integral_const,integral_const,probReal_univ,one_smul,one_smul,
    integral_const_mul] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo.Reserve
end
