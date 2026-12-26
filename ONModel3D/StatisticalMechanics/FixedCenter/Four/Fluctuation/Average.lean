module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar.Integral

/-! The conditional average for an event on the whole free complex
path, in the independent angular increment coordinates of Polar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation

open MeasureTheory PhaseDiagram Window

variable {m : ℕ} {Δ : ℝ} {H : (Fin m → ℂ) → ℝ}

def radii (z : Fin m → ℂ) := fun j => ‖z j‖

theorem continuous_radii : Continuous (radii (m := m)) :=
  continuous_pi fun j => (continuous_apply j).norm

theorem last_radii (z : Fin m → ℂ) : Polar.last (radii z) = ‖Polar.last z‖ := by
  unfold Polar.last
  split
  · rfl
  · exact norm_one.symm

theorem radii_points {T : Fin m → ℝ} (hT : ∀ j, 0 < T j) (u : Fin m → Circle) :
    radii (Polar.points T u) = T :=
  funext fun j => Polar.norm_points_of_nonneg (fun k => (hT k).le) u j

def mass (Δ : ℝ) (T : Fin m → ℝ) :=
  ∫ u, Polar.weight Δ T u ∂XY.product (Fin m)

def tested (Δ : ℝ) (H : (Fin m → ℂ) → ℝ) (T : Fin m → ℝ) :=
  ∫ u, Polar.weight Δ T u * H (Polar.points T u) ∂XY.product (Fin m)

def average (Δ : ℝ) (H : (Fin m → ℂ) → ℝ) (T : Fin m → ℝ) :=
  tested Δ H T / mass Δ T

def adjusted (Δ : ℝ) (H : (Fin m → ℂ) → ℝ) (i : Arm) (x : Sample m) :=
  Real.exp (2*‖x.1 i.2‖*‖Polar.last (x.2 i)‖) * average Δ H (radii (x.2 i))

theorem continuous_weight (Δ : ℝ) :
    Continuous (Function.uncurry (Polar.weight (m := m) Δ)) := by
  unfold Function.uncurry Polar.weight
  refine continuous_finsetProd _ fun j _ => ?_
  have hc : Continuous (fun T : Fin m → ℝ => Polar.rate Δ T j) :=
    ((continuous_apply _).mul (Polar.continuous_prev j)).div_const _
  exact ((hc.comp continuous_fst).mul
    (XY.continuous_re.comp ((continuous_apply j).comp continuous_snd))).rexp

theorem measurable_average (Δ : ℝ) (hH : Measurable H) : Measurable (average Δ H) := by
  have hm := (continuous_weight (m := m) Δ).measurable
  exact ((hm.mul (hH.comp Polar.continuous_points.measurable)).stronglyMeasurable.integral_prod_right'.measurable.div
    hm.stronglyMeasurable.integral_prod_right'.measurable)

theorem measurable_adjusted (Δ : ℝ) (hH : Measurable H) (i : Arm) :
    Measurable (adjusted Δ H i) := by
  have hm : Measurable (fun x : Sample m => x.2 i) := (measurable_pi_apply i).comp measurable_snd
  exact ((measurable_const.mul ((measurable_pi_apply _).comp measurable_fst).norm).mul
    (Polar.continuous_last.measurable.comp hm).norm).exp.mul
      ((measurable_average Δ hH).comp (continuous_radii.measurable.comp hm))

theorem weight_integrable (Δ : ℝ) (T : Fin m → ℝ) :
    Integrable (Polar.weight Δ T) (XY.product (Fin m)) :=
  ((continuous_weight Δ).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem mass_pos (Δ : ℝ) (T : Fin m → ℝ) : 0 < mass Δ T := by
  refine (integral_pos_iff_support_of_nonneg (fun _ => (Polar.weight_pos Δ T _).le)
    (weight_integrable Δ T)).mpr ?_
  have h : Function.support (Polar.weight Δ T) = Set.univ :=
    Set.eq_univ_of_forall fun u => (Polar.weight_pos Δ T u).ne'
  rw [h,measure_univ]
  exact one_pos

theorem tested_integrable (Δ : ℝ) (hH : Measurable H)
    (hp : ∀ z, H z ∈ Set.Icc (0:ℝ) 1) (T : Fin m → ℝ) :
    Integrable (fun u => Polar.weight Δ T u * H (Polar.points T u)) (XY.product (Fin m)) :=
  (weight_integrable Δ T).mul_bdd
    (hH.comp (Polar.continuous_points.comp (continuous_const.prodMk continuous_id)).measurable).aestronglyMeasurable
    (c := 1) (ae_of_all _ fun u => by
      rw [Real.norm_of_nonneg (hp _).1]
      exact (hp _).2)

theorem average_mem (Δ : ℝ) (hH : Measurable H) (hp : ∀ z, H z ∈ Set.Icc (0:ℝ) 1)
    (T : Fin m → ℝ) : average Δ H T ∈ Set.Icc (0:ℝ) 1 := by
  have h := mass_pos Δ T
  refine ⟨div_nonneg (integral_nonneg fun u => mul_nonneg (Polar.weight_pos _ _ _).le
    (hp _).1) h.le,(div_le_one h).mpr ?_⟩
  exact integral_mono (tested_integrable Δ hH hp T) (weight_integrable Δ T)
    (fun u => mul_le_of_le_one_right (Polar.weight_pos _ _ _).le (hp _).2)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation
end
