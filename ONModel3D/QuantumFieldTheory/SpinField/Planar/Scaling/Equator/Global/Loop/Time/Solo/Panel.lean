module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Swap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Prefix.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Profile

/-! Integrate a bounded angular test against the true charge. The power average is compared before the time average is charged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo

open MeasureTheory Filter Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p x : ℝ}

open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Selection.WingMotion (charge_nonneg)

variable {α B C t : ℝ} {f : ℝ → ℝ → ℝ}

theorem signal_bound (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α)
    {g : ℝ → ℝ} (hm : Measurable g) (hb : ∀ θ ∈ Ioo (0:ℝ) (π/2), |g θ| ≤ B) (t : ℝ) :
    smooth α (signal (entropy ν) g) t ≤ B*smooth α (straightLog (entropy ν)) t := by
  have hs := Plane.strip hν
  have hr := Plane.reflection hν
  have h := Prefix.straight hν ha t
  rw [← smooth_scale]
  exact smooth_mono ha (Signal.weighted hs hr ha h hm hb) (h.scale B)
    (fun u => (le_abs_self _).trans (Profile.upper hs hr hm hb u))

theorem cap_pos (p : ℝ) {ε θ : ℝ} (he : 0 < ε) (hθ : 0 < θ) : 0 ≤ cap p ε θ :=
  le_min (le_min (rpow_nonneg (div_nonneg hθ.le he.le) p) zero_le_one)
    (div_nonneg he.le hθ.le)

theorem panel (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α)
    (hp : 0 < p) (hx : exp x ≤ 1) (hf : Measurable (Function.uncurry f))
    (hb : ∀ b ∈ Ioc (0:ℝ) 1, ∀ θ ∈ Ioo (0:ℝ) (π/2), |f b θ| ≤ B)
    (hn : ∀ b ∈ Ioc (0:ℝ) 1, ∀ θ ∈ Ioo (0:ℝ) (π/2), 0 ≤ f b θ)
    (hc : ∀ θ ∈ Ioo (0:ℝ) (π/2),
      mix p (fun b => f b θ) x ≤ C * cap p (exp x) θ) (t : ℝ) :
    Integrable (fun z => smooth α (signal (entropy ν) (f (exp x*z))) t)
      (Potential.Power.law p) ∧
    (∫ z, smooth α (signal (entropy ν) (f (exp x*z))) t ∂Potential.Power.law p) ≤
      C * smooth α (signal (entropy ν) (cap p (exp x))) t := by
  have hs := Plane.strip hν
  have hr := Plane.reflection hν
  have hy := Prefix.straight hν ha t
  let F (z : ℝ) := signal (entropy ν) (f (exp x*z))
  have hm : Measurable (Function.uncurry F) :=
    Profile.measurable hs (f := fun y : ℝ × ℝ => f (exp x*y.1))
      (hf.comp ((measurable_fst.fst.const_mul (exp x)).prodMk measurable_snd)) measurable_snd
  have he (z : ℝ) (hz : z ∈ Ioc 0 1) :
      (∀ u, 0 ≤ F z u) ∧ Weighted α (F z) t ∧
      smooth α (F z) t ≤ B*smooth α (straightLog (entropy ν)) t := by
    have hz' := time_aperture hx hz
    have hf' : Measurable (f (exp x*z)) :=
      hf.comp (show Measurable (fun θ : ℝ => (exp x*z,θ)) by fun_prop)
    exact ⟨Profile.nonneg hs (hn _ hz'),Signal.weighted hs hr ha hy hf' (hb _ hz'),
      signal_bound hν ha hf' (hb _ hz') t⟩
  obtain ⟨hi,hj,hk⟩ := commute ha hp hm he
  refine ⟨hj,?_⟩
  change (∫ z, smooth α (F z) t ∂Potential.Power.law p) ≤ _
  have hm' : Measurable (cap p (exp x)) :=
    cap_measurable measurable_const measurable_const measurable_id
  have hb' : ∀ θ ∈ Ioo (0:ℝ) (π/2), |cap p (exp x) θ| ≤ 1 :=
    fun _ h => cap_bound p (exp_pos x) h
  rw [← hk,← smooth_scale]
  refine smooth_mono ha hi ((Signal.weighted hs hr ha hy hm' hb').scale C) ?_
  intro u
  obtain ⟨_,hi',he'⟩ := Exchange.signal_mix hs hp hx hf hb u
  change mix p (fun b => signal (entropy ν) (f b) u) x ≤ C * signal (entropy ν) (cap p (exp x)) u
  rw [he',signal,← integral_const_mul]
  refine setIntegral_mono_on hi' ((Profile.integrable hs hm' hb' u).const_mul C)
    measurableSet_Ioo ?_
  intro θ hθ
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc _ hθ) (mul_nonneg zero_le_two
    (charge_nonneg hs (exp_pos u) ⟨hθ.1,hθ.2.trans_le (half_le_self pi_pos.le)⟩))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo
end
