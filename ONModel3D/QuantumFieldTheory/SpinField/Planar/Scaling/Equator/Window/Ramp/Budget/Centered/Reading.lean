module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered.Reset

/-! The likelihood of a mixed record against the common white reference.
The containing spin volume may be chosen separately for each record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered

open MeasureTheory Finset White
open StatisticalMechanics NonGaussian Window.Ramp.Dual
open scoped ENNReal

def odds (a : ℝ) := ENNReal.ofReal (Real.exp a)

theorem measurable_odds : Measurable odds := measurable_id.exp.ennreal_ofReal

theorem odds_add (a b : ℝ) : odds (a+b) = odds a * odds b := by
  rw [odds, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rfl

structure Reading (ν : Channel.State) (X : ℝ) (A : Finset Label) (f : Sample → ℝ) : Prop where
  meas : Measurable f
  uses : Uses same A f
  finite : Integrable f (White.law ν X)
  change : ∀ t : Sample → ℝ≥0∞, Measurable t → Reads A t →
    (∫⁻ p, t p ∂White.law ν X) = ∫⁻ p, t p * odds (f p) ∂base

variable {ν : Channel.State} {X : ℝ} {U J : Finset Site} {D : Finset Tag}
    {A B : Finset Label} {f : Sample → ℝ}

theorem reading (X : ℝ) (hν : ResamplesWindow betaChi U ν) (hj : J ⊆ U)
    (hd : ∀ j ∈ D, j.1 ∈ U) :
    Reading ν X (labels J D) (logDensity ν X U J D) := by
  have h := law_density X hν hj hd
  refine ⟨h.meas,h.use,h.finite,?_⟩
  intro t ht hu
  simpa only [odds, logDensity, Real.exp_log (density_pos _ _ _ _ _ _)] using
    observed X hν hj hd ht hu.on

theorem Reading.zero (ν : Channel.State) (X : ℝ) :
    Reading ν X ∅ (fun _ => 0) := by
  refine ⟨measurable_const,fun _ _ _ => rfl,integrable_const _,?_⟩
  intro t ht hu
  obtain ⟨p,_⟩ := (ae_of_all base fun _ => True.intro).exists
  have eq (q) : t q = t p := hu q p fun _ h => (notMem_empty _ h).elim
  simp only [eq, odds, Real.exp_zero, ENNReal.ofReal_one, mul_one,
    lintegral_const, measure_univ]

theorem Reading.mass (h : Reading ν X A f) : (∫⁻ p, odds (f p) ∂base) = 1 := by
  simpa only [lintegral_const, measure_univ, one_mul] using
    (h.change (fun _ => 1) measurable_const (fun _ _ _ => rfl)).symm

theorem Reading.odds_on (h : Reading ν X A f) : Reads A (fun p => odds (f p)) :=
  fun x y hxy => congrArg odds (h.uses x y hxy)

theorem whole (ν : Channel.State) (X : ℝ) (U : Finset Site) (D : Finset Tag) (p : Sample) :
    logDensity ν X U U D p = Real.log (actual ν U p.1) + ∑ j ∈ D, entry X j p := by
  have hf (η : Pattern 2 ∅) : fillRegion ∅ p.1 η = p.1 := by
    funext i
    simp [fillRegion]
  rw [logDensity, White.density, Finset.sdiff_self]
  simp only [White.fill, hf, integral_const, probReal_univ, one_smul, White.weight]
  rw [Real.log_mul (positive _ _ _).ne' (Real.exp_pos _).ne', Real.log_exp]

theorem Reading.transfer {g : Sample → ℝ} (h : Reading ν X A f) (k : Reading ν X B g)
    (hAB : A ⊆ B) :
    (∫⁻ p, odds (f p - g p) ∂White.law ν X) = 1 := by
  refine (k.change _ (measurable_odds.comp (h.meas.sub k.meas))
    (fun x y e => congrArg odds (congrArg₂ (· - ·) (h.uses.mono hAB x y e)
      (k.uses x y e)))).trans ?_
  change (∫⁻ p, odds (f p - g p) * odds (g p) ∂base) = 1
  simp only [← odds_add, sub_add_cancel]
  exact h.mass

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered
end
