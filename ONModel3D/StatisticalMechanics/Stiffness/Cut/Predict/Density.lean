module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Part
public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Field
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Region
import Mathlib.Tactic.Ring

/-! The explicit prediction of an exterior reading from a finite set is the
conditional mean of a Gibbs state. The interaction inside the set cancels, and
the rest reads only the frontier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut

open Filter MeasureTheory CenterPlane
open Markov (given posterior pinned Resampled)
open Directional (adjacent)
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {S : Finset Site}
  {F : SpinConfiguration N → ℝ} {σ τ ρ : SpinConfiguration N}

theorem fill_self (S : Finset Site) (τ σ : SpinConfiguration N) {x : Site} (hx : x ∈ S) :
    fillRegion S τ (fun i => σ i.val) x = σ x := dite_eq_left hx

theorem bulk_congr (h : ∀ x ∈ S, σ x = ρ x) : bulk S σ = bulk S ρ := by
  unfold bulk
  refine congrArg (· / 2) (Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_)
  rw [h x hx, h y (Finset.mem_filter.mp hy).2]

/-- Only the spins on the frontier meet the exterior. -/
theorem link_congr (h : ∀ x ∈ frontier S, σ x = ρ x) (τ : SpinConfiguration N) :
    link S σ τ = link S ρ τ := by
  unfold link
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  have hy' := Finset.mem_sdiff.mp hy
  rw [h x (Finset.mem_filter.mpr ⟨hx, y, hy'.1, hy'.2⟩)]

theorem weight_eq (β : ℝ) (S : Finset Site) (τ : SpinConfiguration N) (η : Pattern N S) :
    weight β S (fun x => (τ x).val) η =
      Real.exp (β * (bulk S (fillRegion S τ η) + link S (fillRegion S τ η) τ)) := by
  rw [weight_fill]
  refine congrArg (fun t => Real.exp (β * t)) ((Color.sum_incident S
    (g := fun x y => ⟪(fillRegion S τ η x).val, (fillRegion S τ η y).val⟫_ℝ)
    fun x y => real_inner_comm _ _).trans (congrArg _ ?_))
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y hy => ?_
  rw [show fillRegion S τ η y = τ y from dite_eq_right (Finset.mem_sdiff.mp hy).2]

theorem normalizer_eq (β : ℝ) (S : Finset Site) (τ : SpinConfiguration N) :
    normalizer β S τ = ∫ η, weight β S (fun x => (τ x).val) η ∂reference N S := by
  simp only [weight_eq]
  rfl

theorem normalizer_pos (β : ℝ) (S : Finset Site) (τ : SpinConfiguration N) :
    0 < normalizer β S τ := normalizer_eq β S τ ▸ partition_pos β S _

/-- The update density of the spins in `S`. -/
def redraw (β : ℝ) (S : Finset Site) : C(SpinConfiguration N × Pattern N S, ℝ) :=
  ⟨fun p => conditionalDensity β S p.1 p.2, (continuous_conditionalDensity N S).comp
    ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)⟩

theorem redraw_pos (β : ℝ) (S : Finset Site) (p : SpinConfiguration N × Pattern N S) :
    0 < redraw β S p := conditionalDensity_pos _ _ _ _

theorem redraw_resampled (hg : IsGibbsState β ν) (S : Finset Site) :
    Resampled (redraw β S) ν := by
  intro H
  obtain ⟨e⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  have h := ExternalField.isFieldGibbs_iff.mp (ExternalField.isFieldGibbs_zero (e := e).mpr hg) S H
  rw [h]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  exact (ExternalField.fieldResample_zero β e S H σ).trans (Markov.resample_eq β S H σ)

theorem pinned_eq (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) (S : Finset Site)
    {F : C(SpinConfiguration N, ℝ)} (hF : DependsOn (⇑F) ((S : Set Site)ᶜ))
    (σ : SpinConfiguration N) :
    pinned (redraw β S) F ν (fun i => σ i.val) =
      Real.exp (β * bulk S σ) * tilt β ν S F σ := by
  rw [pinned, tilt, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun τ => ?_)
  have h1 : F (fillRegion S τ fun i => σ i.val) = F τ := hF fun x hx => dite_eq_right hx
  have h2 : bulk S (fillRegion S τ fun i => σ i.val) = bulk S σ :=
    bulk_congr fun x hx => fill_self S τ σ hx
  have h3 : link S (fillRegion S τ fun i => σ i.val) τ = link S σ τ :=
    link_congr (fun x hx => fill_self S τ σ (Finset.mem_filter.mp hx).1) τ
  change F (fillRegion S τ fun i => σ i.val) * conditionalDensity β S τ (fun i => σ i.val) = _
  rw [conditionalDensity, ← normalizer_eq, weight_eq, h1, h2, h3, mul_add, Real.exp_add]
  ring

theorem predict_eq (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) (S : Finset Site)
    {F : C(SpinConfiguration N, ℝ)} (hF : DependsOn (⇑F) ((S : Set Site)ᶜ)) :
    predict β ν S F = posterior (redraw β S) F ν := by
  funext σ
  have h1 := pinned_eq β ν S (F := 1) (fun _ _ _ => rfl) σ
  rw [posterior, pinned_eq β ν S hF, h1, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rfl

theorem continuous_link (S : Finset Site) :
    Continuous fun p : SpinConfiguration N × SpinConfiguration N => link S p.1 p.2 :=
  continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
    (continuous_subtypeVal.comp ((continuous_apply x).comp continuous_fst)).inner (𝕜 := ℝ)
      (continuous_subtypeVal.comp ((continuous_apply y).comp continuous_snd))

private theorem continuous_mass (β : ℝ) (S : Finset Site) :
    Continuous fun τ : SpinConfiguration N => ∫ η, weight β S (fun x => (τ x).val) η ∂reference N S := by
  let w (τ : SpinConfiguration N) (η : Pattern N S) : ℝ := weight β S (fun x => (τ x).val) η
  have hw : Continuous w.uncurry := by
    refine continuous_weight_param (t := fun _ => β)
      (b := fun p : SpinConfiguration N × Pattern N S => fun x => (p.1 x).val)
      continuous_const ?_ continuous_snd
    exact continuous_pi fun x =>
      continuous_subtypeVal.comp ((continuous_apply x).comp continuous_fst)
  have ht := continuous_parametric_integral_of_continuous (μ := reference N S) hw isCompact_univ
  rw [Measure.restrict_univ] at ht
  exact ht

theorem continuous_normalizer (β : ℝ) (S : Finset Site) :
    Continuous fun τ : SpinConfiguration N => normalizer β S τ := by
  simp only [normalizer_eq]
  exact continuous_mass β S

/-- The weight of the exterior `τ` when `S` shows the spins of `σ`. -/
def crossWeight (β : ℝ) (S : Finset Site) (σ τ : SpinConfiguration N) : ℝ :=
  Real.exp (β * link S σ τ) / normalizer β S τ

theorem crossWeight_pos (β : ℝ) (S : Finset Site) (σ τ : SpinConfiguration N) : 0 < crossWeight β S σ τ :=
  div_pos (Real.exp_pos _) (normalizer_pos β S τ)

theorem continuous_crossWeight (β : ℝ) (S : Finset Site) :
    Continuous fun p : SpinConfiguration N × SpinConfiguration N => crossWeight β S p.1 p.2 :=
  ((continuous_const.mul (continuous_link S)).rexp).div
    ((continuous_normalizer β S).comp continuous_snd) fun p => (normalizer_pos β S p.2).ne'

theorem continuous_crossWeight_right (β : ℝ) (S : Finset Site) (σ : SpinConfiguration N) :
    Continuous fun τ => crossWeight β S σ τ := by
  have h : Continuous fun τ : SpinConfiguration N => (σ, τ) :=
    continuous_const.prodMk continuous_id
  simpa only [Function.comp_def] using (continuous_crossWeight β S).comp h

theorem integrable_crossWeight (hF : Continuous F) (β : ℝ) (S : Finset Site) (σ : SpinConfiguration N) :
    Integrable (fun τ => F τ * crossWeight β S σ τ) ν.toMeasure :=
  (hF.mul (continuous_crossWeight_right β S σ)).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem tilt_one_pos (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) (S : Finset Site)
    (σ : SpinConfiguration N) : 0 < tilt β ν S (fun _ => 1) σ := by
  have hi := integrable_crossWeight (ν := ν) (F := fun _ => 1) continuous_const β S σ
  refine (integral_pos_iff_support_of_nonneg (fun τ => ?_) hi).mpr ?_
  · exact mul_nonneg zero_le_one (crossWeight_pos β S σ τ).le
  · rw [Function.support_eq_univ fun τ => (mul_pos one_pos (crossWeight_pos β S σ τ)).ne', measure_univ]
    exact zero_lt_one

/-- The bound of the reading bounds the prediction. -/
theorem abs_predict_le (hF : Continuous F) {B : ℝ} (hB : ∀ σ, |F σ| ≤ B) (σ : SpinConfiguration N) :
    |predict β ν S F σ| ≤ B := by
  have h1 := tilt_one_pos β ν S σ
  rw [predict, abs_div, abs_of_pos h1, div_le_iff₀ h1]
  refine abs_integral_le_integral_abs.trans ((integral_mono (integrable_crossWeight hF β S σ).abs
    ((integrable_crossWeight (F := fun _ => 1) continuous_const β S σ).const_mul B) fun τ => ?_).trans_eq
      (integral_const_mul _ _))
  change |F τ * crossWeight β S σ τ| ≤ B * (1 * crossWeight β S σ τ)
  rw [abs_mul, abs_of_pos (crossWeight_pos β S σ τ), one_mul]
  exact mul_le_mul_of_nonneg_right (hB τ) (crossWeight_pos β S σ τ).le

theorem tilt_congr (h : ∀ x ∈ frontier S, σ x = ρ x) (F : SpinConfiguration N → ℝ) :
    tilt β ν S F σ = tilt β ν S F ρ := by
  simp only [tilt, link_congr h]

theorem dependsOn_predict (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N))
    (S : Finset Site) (F : SpinConfiguration N → ℝ) :
    DependsOn (predict β ν S F) (frontier S : Set Site) := fun σ ρ h => by
  rw [predict, predict, tilt_congr h, tilt_congr h]

theorem continuous_predict (hF : Continuous F) (hd : DependsOn F ((S : Set Site)ᶜ)) :
    Continuous (predict β ν S F) := by
  have h := predict_eq β ν S (F := ⟨F, hF⟩) hd
  change predict β ν S F = _ at h
  rw [h]
  let κ : C(Unit × SpinConfiguration N × Pattern N S, ℝ) :=
    (redraw β S).comp ⟨Prod.snd, continuous_snd⟩
  exact (Markov.continuous_posterior κ (fun p => redraw_pos β S p.2) ⟨F, hF⟩).comp
    ((continuous_const (y := ((), ν))).prodMk continuous_id)

theorem predict_ae (hg : IsGibbsState β ν) (hF : Continuous F)
    (hd : DependsOn F ((S : Set Site)ᶜ)) :
    predict β ν S F =ᵐ[ν.toMeasure] given ν S F := by
  have h := predict_eq β ν S (F := ⟨F, hF⟩) hd
  change predict β ν S F = _ at h
  rw [h]
  exact (Markov.given_eq_posterior (redraw_pos β S) (redraw_resampled hg S) ⟨F, hF⟩).symm

theorem hasPrediction (hg : IsGibbsState β ν) : HasPrediction β ν := fun S F hF hd =>
  ⟨continuous_predict hF hd, predict_ae hg hF hd, dependsOn_predict β ν S F,
    fun _ hB σ => abs_predict_le hF hB σ⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut
end
