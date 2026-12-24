module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Fit
public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Predict.Gain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The quadrant derivative of one prediction at one site, for a fixed set of
observed sites, continuity/scalar-variance/average.md, section 1. The larger
cubes around the site cost the increments of the prediction in these cubes and
gain a power of their radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut

open MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Mark (Axes)
open Color (shade paint cover Disintegrates)

variable {N : ℕ+} {β C CD : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : SpinConfiguration N → ℝ} {S A B : Finset Site} {x : Site} {q r J : ℕ}
  {K : Site → SpinConfiguration N → ℝ}

open scoped Classical in
/-- The square root of the increment of `W` in a cube which meets the frontier. -/
def incr (W : Finset Site → ℝ) (S : Finset Site) (x : Site) (r : ℕ) : ℝ :=
  if IsNear S x r then √(W (S ∪ cell x r) - W (S \ cell x r)) else 0

theorem incr_nonneg (W : Finset Site → ℝ) (S : Finset Site) (x : Site) (r : ℕ) :
    0 ≤ incr W S x r := by
  unfold incr
  split_ifs
  exacts [Real.sqrt_nonneg _, le_rfl]

theorem frontier_subset_sdiff (h : ¬IsNear S x r) : frontier S ⊆ S \ cell x r := fun y hy =>
  Finset.mem_sdiff.mpr ⟨frontier_subset S hy, fun hc => h ⟨y, hy, hc⟩⟩

/-- An increment inside a cube is at most the increment of the cube. -/
theorem sqrt_gain_le (hg : IsGibbsState β ν) (hF : Continuous F)
    (hd : DependsOn F ((S : Set Site)ᶜ)) (h1 : S \ cell x r ⊆ A) (h2 : A ⊆ B) (h3 : B ⊆ S) :
    √(gain ν F B - gain ν F A) ≤ incr (fun T => gain ν F T) S x r := by
  unfold incr
  split_ifs with h
  · have e1 := gain_mono (ν := ν) hF (Finset.coe_subset.mpr h1)
    have e2 := gain_mono (ν := ν) hF (Finset.coe_subset.mpr (h3.trans
      (Finset.subset_union_left (s₂ := cell x r))))
    exact Real.sqrt_le_sqrt (by linarith only [e1, e2])
  · have hf := (frontier_subset_sdiff h).trans h1
    rw [gain_eq_of_frontier hg hF hd h3 (hf.trans h2),
      gain_eq_of_frontier hg hF hd (h2.trans h3) hf, sub_self, Real.sqrt_zero]

/-- The quadrant derivative with an arbitrary local reading instead of the score. -/
def respond (β : ℝ) (E : Axes N) (g : Site → SpinConfiguration N → Signs → ℝ)
    (H : SpinConfiguration N → ℝ) (D : Site → SpinConfiguration N → ℝ) (x : Site)
    (η : SpinConfiguration N) : ℝ :=
  ∫ ω, sign (ω.1 x) * sign (ω.2 x) * D x (paint E ω.1 ω.2 (cover E η)) ∂signLaw β E η +
    signCov β E η (lift E H η) (g x η)

theorem slope_eq_respond (H : SpinConfiguration N → ℝ) (D : Site → SpinConfiguration N → ℝ) :
    slope β E H D = respond β E (score β E) H D := rfl

theorem measurable_respond (hβ : 0 ≤ β) {g : Site → SpinConfiguration N → Signs → ℝ} {b : ℝ}
    (hg : IsReading g b) {H : SpinConfiguration N → ℝ} (hH : Continuous H)
    {D : Site → SpinConfiguration N → ℝ} (hD : ∀ x, Continuous (D x)) (x : Site) :
    Measurable (respond β E g H D x) := by
  have hs (y : Site) : Continuous fun z : SpinConfiguration N × Signs => sign (z.2.1 y) :=
    (Frozen.continuous_sign y).comp (continuous_fst.comp continuous_snd)
  have ht (y : Site) : Continuous fun z : SpinConfiguration N × Signs => sign (z.2.2 y) :=
    (Frozen.continuous_sign y).comp (continuous_snd.comp continuous_snd)
  have hc := hg.continuous x
  have hl := continuous_lift (E := E) hH
  exact (measurable_integral_signs hβ (((hs x).mul (ht x)).mul (continuous_lift (hD x))).measurable).add
    ((measurable_integral_signs hβ (hl.mul hc).measurable).sub
      ((measurable_integral_signs hβ hl.measurable).mul (measurable_integral_signs hβ hc.measurable)))

theorem abs_flip_le {D : SpinConfiguration N → ℝ} (hD : Continuous D) (x : Site)
    (η : SpinConfiguration N) :
    |∫ ω, sign (ω.1 x) * sign (ω.2 x) * D (paint E ω.1 ω.2 (cover E η)) ∂signLaw β E η| ≤
      root β E D η := by
  have h := abs_integral_mul_le (β := β) (E := E) hD zero_le_one
    (g := fun ω => sign (ω.1 x) * sign (ω.2 x))
    (fun ω => by rw [abs_mul, abs_sign, abs_sign, one_mul]) η
  rw [one_mul] at h
  refine le_trans (le_of_eq (congrArg abs (integral_congr_ae (ae_of_all _ fun ω => ?_)))) h
  exact mul_comm _ _

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut
end
