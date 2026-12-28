module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Variation.Average

/-! On the product space average only the first coordinate.
The second coordinate is unrestricted and the error is integrated
against the original product of the two marginal laws. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Variation

open MeasureTheory Filter
open Compact (Approx Joint)

variable {Ω I J : Type} [m : MeasurableSpace Ω]
    [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {μ : Measure Ω} {u : Ω → I} {f g : Ω → ℝ}
    [IsFiniteMeasure μ] {K R : Ω × Ω → ℝ}

theorem integrable_strip (hk : Integrable K (μ.prod μ)) (s : Set Ω) :
    Integrable K ((μ.restrict s).prod μ) := by
  simpa only [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ] using
    (hk.integrableOn (s := s ×ˢ Set.univ))

theorem integrable_project (hu : Measurable u) (hk : Integrable K (μ.prod μ)) :
    Integrable (project μ u K) (μ.prod μ) := by
  let G (i : I) (q : Ω × Ω) := (∫ x in cell u i, K (x,q.2) ∂μ) / μ.real (cell u i)
  refine integrable_select (hu.comp measurable_fst) (G := G) ?_
  intro i
  exact ((integrable_strip hk (cell u i)).integral_prod_right.div_const _).comp_snd μ

theorem project_contract (hu : Measurable u) (hk : Integrable K (μ.prod μ))
    (hr : Integrable R (μ.prod μ)) :
    (∫ q, |project μ u K q - project μ u R q| ∂μ.prod μ) ≤
      ∫ q, |K q - R q| ∂μ.prod μ := by
  have hf : Integrable (fun q => |project μ u K q - project μ u R q|) (μ.prod μ) :=
    ((integrable_project hu hk).sub (integrable_project hu hr)).abs
  have hg : Integrable (fun q => |K q - R q|) (μ.prod μ) := (hk.sub hr).abs
  rw [integral_prod_symm _ hf, integral_prod_symm _ hg]
  refine integral_mono_ae hf.integral_prod_right hg.integral_prod_right ?_
  filter_upwards [hk.prod_left_ae,hr.prod_left_ae] with y hy hz
  exact average_contract hu hy hz

omit [MeasurableSpace I] [MeasurableSingletonClass I] [IsFiniteMeasure μ] in
theorem cell_nonzero (μ : Measure Ω) (u : Ω → I) :
    ∀ᵐ x ∂μ, μ (cell u (u x)) ≠ 0 := by
  have h : ∀ᵐ x ∂μ, ∀ i, μ (cell u i) = 0 → u x ≠ i := by
    refine ae_all_iff.mpr fun i => ?_
    by_cases hz : μ (cell u i) = 0
    · have hn : ∀ᵐ x ∂μ, x ∉ cell u i := by rw [ae_iff]; simpa using hz
      exact hn.mono fun _ hi _ => hi
    exact .of_forall fun _ he => (hz he).elim
  exact h.mono fun x hx he => hx _ he rfl

theorem project_same (hu : Measurable u)
    (h : ∀ x z y, u x = u z → R (x,y) = R (z,y)) :
    project μ u R =ᵐ[μ.prod μ] R := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (cell_nonzero μ u)] with q hq
  have he : Set.EqOn (fun a => R (a,q.2)) (fun _ => R q) (cell u (u q.1)) :=
    fun _ ha => h _ _ _ ha
  have hp : 0 < μ.real (cell u (u q.1)) := ENNReal.toReal_pos hq (measure_ne_top μ _)
  rw [project,average,setIntegral_congr_fun (measurable_cell hu _) he,
    setIntegral_const,smul_eq_mul,mul_div_cancel_left₀ _ hp.ne']

theorem project_error (hu : Measurable u) (hk : Integrable K (μ.prod μ))
    (hr : Integrable R (μ.prod μ)) (h : ∀ x z y, u x = u z → R (x,y) = R (z,y)) :
    (∫ q, |K q - project μ u K q| ∂μ.prod μ) ≤
      2 * ∫ q, |K q - R q| ∂μ.prod μ := by
  have ha : Integrable (fun q => |K q - R q|) (μ.prod μ) := (hk.sub hr).abs
  have hb : Integrable (fun q => |project μ u K q - project μ u R q|) (μ.prod μ) :=
    ((integrable_project hu hk).sub (integrable_project hu hr)).abs
  rw [two_mul]
  refine le_trans ?_ (add_le_add le_rfl (project_contract hu hk hr))
  rw [← integral_add ha hb]
  refine integral_mono_ae (hk.sub (integrable_project hu hk)).abs (ha.add hb) ?_
  filter_upwards [project_same hu h] with q hq
  change |K q - project μ u K q| ≤ |K q - R q| + |project μ u K q - project μ u R q|
  rw [hq,abs_sub_comm (project μ u K q)]
  exact abs_sub_le _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Variation
