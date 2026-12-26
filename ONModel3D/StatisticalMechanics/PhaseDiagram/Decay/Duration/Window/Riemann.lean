module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Window.Slice
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Region

/-! The Riemann sum on a finite product of three-dimensional lattices, in the units
of the empirical measures of occupation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open Filter MeasureTheory
open Selector
open Selector.Circle
open scoped Classical Topology


open Finset
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Tensor (corner)
open scoped ENNReal

variable {n R L : ℕ}

/-- The table of lower corners of the cells containing the points. -/
def corners (R : ℕ) (p : Fin n → Space) : Fin n → Site := fun v => corner R (p v)

theorem measurable_corners (R n : ℕ) :
    Measurable (corners R : (Fin n → Space) → Fin n → Site) :=
  Measurable.of_eval fun v => (Tensor.measurable_corner R).comp (measurable_pi_apply v)

theorem volume_corners (hR : 0 < R) (x : Fin n → Site) :
    volume.real (corners R ⁻¹' {x}) = (1 / (R : ℝ) ^ 3) ^ n := by
  have he : corners R ⁻¹' {x} =
      Set.univ.pi (fun v => corner R ⁻¹' {x v}) := by
    ext p
    simp [corners, funext_iff]
  rw [he, Measure.real, volume_pi_pi, ENNReal.toReal_prod]
  change (∏ v, volume.real (corner R ⁻¹' {x v})) = _
  simp only [Tensor.volume_corner hR, prod_const, card_univ, Fintype.card_fin, one_div]

/-- Finite sums over tables, allowing restrictions on the positions. -/
theorem integral_corners (hR : 0 < R) (T : Finset (Fin n → Site)) (F : (Fin n → Site) → ℝ) :
    (∫ p, if corners R p ∈ T then F (corners R p) else 0) =
      ∑ x ∈ T, (1 / (R : ℝ) ^ 3) ^ n * F x := by
  have hm (x : Fin n → Site) : MeasurableSet (corners R ⁻¹' {x}) :=
    measurable_corners R n (measurableSet_singleton _)
  have hv (x : Fin n → Site) : volume (corners R ⁻¹' {x}) ≠ ⊤ := by
    intro h
    have hp := volume_corners hR x
    rw [Measure.real, h, ENNReal.toReal_top] at hp
    exact (by positivity : 0 < (1 / (R : ℝ) ^ 3) ^ n).ne hp
  have he (p : Fin n → Space) : (if corners R p ∈ T then F (corners R p) else 0) =
      ∑ x ∈ T, (corners R ⁻¹' {x}).indicator (fun _ => F x) p := by
    simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, sum_ite_eq]
  simp only [he]
  rw [integral_finsetSum _ fun x _ => (integrable_indicator_iff (hm x)).mpr
    (integrableOn_const (hv x))]
  exact sum_congr rfl fun x _ => by rw [integral_indicator_const _ (hm x), volume_corners hR,
    smul_eq_mul]

theorem corners_bounded (hR : 1 ≤ R) {p : Fin n → Space}
    (hp : corners R p ∈ tables L R (Fin n)) :
    p ∈ Metric.closedBall 0 (2 * L + 2 : ℝ) := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro v
  have ht := Tensor.norm_point_le hR (Fintype.mem_piFinset.mp hp v)
  have h1 := norm_sub_norm_le (p v) (Tensor.point R (corner R (p v)))
  rw [norm_sub_rev] at h1
  have h2 : 2 / (R : ℝ) ≤ 2 := div_le_self zero_le_two (by exact_mod_cast hR)
  unfold corners at ht
  linarith [Tensor.norm_corner_le hR (p v)]

/-- Only a pointwise eventual upper bound is needed. The integrals of its positive excess
go to zero by dominated convergence. -/
theorem integral_eventually_le {X : Type} [MeasurableSpace X] {μ : Measure X}
    {F : ℕ → X → ℝ} {G B : X → ℝ} (hB : Integrable B μ) (hG : Integrable G μ)
    (hG0 : ∀ p, 0 ≤ G p) (hF : ∀ R, Measurable (F R))
    (hbound : ∀ᶠ R in atTop, ∀ p, 0 ≤ F R p ∧ F R p ≤ B p)
    (hlim : ∀ p, ∀ᶠ R in atTop, F R p ≤ G p)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, (∫ p, F R p ∂μ) ≤ (∫ p, G p ∂μ) + ε := by
  let E (R : ℕ) (p : X) := max (F R p - G p) 0
  have hm (R) : AEStronglyMeasurable (E R) μ :=
    ((hF R).aestronglyMeasurable.sub hG.aestronglyMeasurable).sup aestronglyMeasurable_const
  have hb : ∀ᶠ R in atTop, ∀ᵐ p ∂μ, ‖E R p‖ ≤ B p := by
    filter_upwards [hbound] with R hR
    refine .of_forall fun p => ?_
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le ((sub_le_self _ (hG0 _)).trans (hR p).2) ((hR p).1.trans (hR p).2)
  have ht : Tendsto (fun R => ∫ p, E R p ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero X ℝ (μ := μ)]
    refine tendsto_integral_filter_of_dominated_convergence B (.of_forall hm) hb hB
      (.of_forall fun p => ?_)
    exact tendsto_const_nhds.congr' ((hlim p).mono fun R hR =>
      (max_eq_right (sub_nonpos.mpr hR)).symm)
  filter_upwards [ht.eventually_le_const hε, hb, hbound] with R hR hR' hpos
  have hi : Integrable (E R) μ := hB.mono' (hm R) hR'
  refine (integral_mono_of_nonneg ?_ (hG.add hi) ?_).trans ?_
  · exact .of_forall fun p => (hpos p).1
  · exact .of_forall fun p => by
      change F R p ≤ G p + max (F R p - G p) 0
      linarith [le_max_left (F R p - G p) 0]
  · simp only [Pi.add_apply]
    rw [integral_add hG hi]
    exact add_le_add le_rfl hR

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
