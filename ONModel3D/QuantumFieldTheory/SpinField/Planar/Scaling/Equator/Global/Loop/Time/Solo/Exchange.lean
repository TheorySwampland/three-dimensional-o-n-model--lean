module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Profile
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Sector.Weight
import UniqueCFT.Entropy.Inner.Parameter

/-! Angle and opening are averaged against separate measures.
A bounded test on the support of the power law is enough to swap these
averages while retaining the original straight charge. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo.Exchange

open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

open Potential.Power (law probability support)
open UniqueCFT.Selection.WingMotion (charge_nonneg)

theorem signal_mix {S : Finset Sweep.Site → ℝ} {M p x B : ℝ}
    {f : ℝ → ℝ → ℝ} (hs : StripEntropy S M) (hp : 0 < p) (hx : exp x ≤ 1)
    (hf : Measurable (Function.uncurry f))
    (hb : ∀ b ∈ Ioc (0:ℝ) 1, ∀ θ ∈ Ioo (0:ℝ) (π/2), |f b θ| ≤ B) (t : ℝ) :
    Integrable (fun z => signal S (f (exp x*z)) t) (law p) ∧
      IntegrableOn (fun θ => mix p (fun b => f b θ) x * Inner.fullProfile S (exp t) θ)
        (Ioo 0 (π/2)) ∧
      mix p (fun b => signal S (f b) t) x =
        ∫ θ in Ioo 0 (π/2), mix p (fun b => f b θ) x * Inner.fullProfile S (exp t) θ := by
  let _ := probability hp
  let F (z θ : ℝ) := f (exp x*z) θ * Inner.fullProfile S (exp t) θ
  have hm : Measurable (Function.uncurry F) :=
    (hf.comp ((measurable_fst.const_mul (exp x)).prodMk measurable_snd)).mul
      (((Inner.measurable_fullCharge S (exp t)).comp measurable_snd).const_mul 2)
  have hi : Integrable (Function.uncurry F) ((law p).prod (volume.restrict (Ioo 0 (π/2)))) := by
    have hh := ((Probe.Straight.Side.Sector.fullProfile_integrable hs t).const_mul B).comp_snd (law p)
    refine hh.mono' hm.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (support p),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)] with a ha hθ
    have hv : exp x*a.1 ∈ Ioc (0:ℝ) 1 :=
      ⟨mul_pos (exp_pos _) ha.1,(mul_le_of_le_one_right (exp_pos _).le ha.2).trans hx⟩
    have hn : 0 ≤ Inner.fullProfile S (exp t) a.2 :=
      mul_nonneg zero_le_two (charge_nonneg hs (exp_pos t)
        ⟨hθ.1,hθ.2.trans_le (half_le_self pi_pos.le)⟩)
    change ‖f (exp x*a.1) a.2 * Inner.fullProfile S (exp t) a.2‖ ≤ B * Inner.fullProfile S (exp t) a.2
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_right (hb _ hv _ hθ) hn
  have he (θ) : (∫ z, F z θ ∂law p) =
      mix p (fun b => f b θ) x * Inner.fullProfile S (exp t) θ :=
    integral_mul_const _ _
  refine ⟨hi.integral_prod_left,?_,?_⟩
  · have hu : IntegrableOn (fun θ => ∫ z, F z θ ∂law p) (Ioo 0 (π/2)) := hi.integral_prod_right
    simp_rw [he] at hu
    exact hu
  unfold mix signal
  rw [integral_integral_swap (f := F) hi]
  exact integral_congr_ae (.of_forall he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo.Exchange
