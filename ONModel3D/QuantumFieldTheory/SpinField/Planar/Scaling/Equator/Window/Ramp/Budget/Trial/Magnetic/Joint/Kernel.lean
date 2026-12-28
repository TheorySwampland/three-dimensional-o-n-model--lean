module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Evidence

/-! # Conditional law of the independent old magnetic and Gaussian channels -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Joint

open StatisticalMechanics.FixedCenter.Five

private theorem normalized {I E : Type} [DecidableEq I] [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (f : I → E → ℝ)
    (hf : ∀ j, Measurable (f j)) (hp : ∀ j z, 0 ≤ f j z)
    (h : ∀ j, (∫⁻ z, ENNReal.ofReal (f j z) ∂μ) = 1) (s : Finset I) :
    (∫⁻ y, ENNReal.ofReal (∏ j ∈ s, f j (y j)) ∂Measure.infinitePi (fun _ : I => μ)) = 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    let g := fun y : I → E => ENNReal.ofReal (∏ k ∈ insert j s, f k (y k))
    have hg : Measurable g :=
      (Finset.measurable_fun_prod _ fun k _ => (hf k).comp (measurable_pi_apply k)).ennreal_ofReal
    have hr := White.refresh μ j
    have ht : Measurable fun p : (I → E) × E => g (Function.update p.1 j p.2) :=
      hg.comp hr.measurable
    have he (y : I → E) (z : E) :
        g (Function.update y j z) =
          ENNReal.ofReal (f j z) * ENNReal.ofReal (∏ k ∈ s, f k (y k)) := by
      rw [← ENNReal.ofReal_mul (hp ..)]
      unfold g
      rw [prod_insert hj,Function.update_self]
      exact congrArg ENNReal.ofReal (congrArg (_ * ·) (prod_congr rfl fun k hk => by
        rw [Function.update_of_ne (show k ≠ j from fun e => hj (e ▸ hk))]))
    rw [← hr.lintegral_comp hg,lintegral_prod _ ht.aemeasurable]
    refine Eq.trans (lintegral_congr fun y => ?_) ih
    simp only [he,lintegral_mul_const _ (hf j).ennreal_ofReal,h,one_mul]

variable (X : ℝ) (D : Finset White.Tag) (A : Finset Tag) (σ : Channel.Field)

theorem gaussian_mass :
    (∫⁻ z, ENNReal.ofReal (gaussian X D z σ) ∂White.noise) = 1 := by
  let f := fun j z => Real.exp (White.score (White.signal X j σ) z)
  have h : Measurable fun z : Channel.Vector => (σ,fun _ : White.Tag => z) :=
    measurable_const.prodMk (Measurable.of_eval fun _ => measurable_id)
  have hf (j : White.Tag) : Measurable (f j) := ((White.measurable_entry X j).comp h).exp
  have hm (j : White.Tag) : (∫⁻ z, ENNReal.ofReal (f j z) ∂Heat.noise (Fin 2)) = 1 := by
    simpa only [mul_one,lintegral_const,measure_univ,f] using
      (White.tilt (White.signal X j σ) (fun _ => 1) measurable_const).symm
  simp only [gaussian,Real.exp_sum,White.entry]
  exact normalized (Heat.noise (Fin 2)) f hf (fun _ _ => (Real.exp_pos _).le) hm D

theorem sign_mass (z : White.Tag → Channel.Vector) :
    (∫⁻ y, ENNReal.ofReal (factor A ((σ,z),y)) ∂bits) = 1 := by
  let f := fun j : Tag => Relay.trial j.2.1 j.2.2 σ
  have hp (j : Tag) (y : Relay.Bit) : 0 ≤ f j y := by
    exact (by norm_num : (0:ℝ) ≤ 1/2).trans (Relay.trial_bound ..).1
  have hm (j : Tag) : (∫⁻ y, ENNReal.ofReal (f j y) ∂fair) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (ae_of_all _ (hp j)),
      integral_fair]
    exact (congrArg ENNReal.ofReal (Relay.trial_mass ..)).trans ENNReal.ofReal_one
  exact normalized fair f (fun _ => measurable_of_finite _) hp hm A

def likelihood (p : Output) : ℝ :=
  factor A ((σ,p.1),p.2) * gaussian X D p.1 σ

theorem likelihood_pos (p : Output) : 0 < likelihood X D A σ p :=
  mul_pos (factor_pos ..) (Real.exp_pos _)

theorem measurable_likelihood : Measurable (Function.uncurry (likelihood X D A)) := by
  have hs : Measurable fun w : Channel.Field × Output => ((w.1,w.2.1),w.2.2) :=
    (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
  exact ((measurable_factor A).comp hs).mul
    ((Finset.measurable_fun_sum D fun j _ => (White.measurable_entry X j).comp hs.fst).exp)

theorem continuous_likelihood (p : Output) :
    Continuous fun τ => likelihood X D A τ p := by
  obtain ⟨σ,_⟩ := (ae_of_all White.spins (fun _ => True.intro)).exists
  exact (continuous_factor A ((σ,p.1),p.2)).mul
    ((continuous_finsetSum D fun j _ => (White.continuous_entry X j).comp
      (continuous_id.prodMk (continuous_const (y := p.1)))).rexp)

theorem likelihood_mass :
    (∫⁻ p, ENNReal.ofReal (likelihood X D A σ p) ∂referenceLaw) = 1 := by
  have hm : Measurable fun p => ENNReal.ofReal (likelihood X D A σ p) :=
    ((measurable_likelihood X D A).comp measurable_prodMk_left).ennreal_ofReal
  rw [lintegral_prod _ hm.aemeasurable]
  refine Eq.trans (lintegral_congr fun z => ?_) (gaussian_mass X D σ)
  simp only [likelihood, ENNReal.ofReal_mul (factor_pos ..).le,
    lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,sign_mass,one_mul]

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
