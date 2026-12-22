module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Walk.Total
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-! A joint measure on the holding-time records. It includes the last
stay and leaves the terminal partition function to the integrand. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Walk

open MeasureTheory
open scoped ENNReal

variable {I E : Type} [Fintype E] [DecidableEq I] (g : Graph I E)

def history (b : I) (a : I) : List I → History I → Measure (History I)
  | [], h => (volume.restrict (Set.Ioo 0 (h 0 b))).map (record b h)
  | j::w, h => ENNReal.ofReal (g.jump a j) •
      (volume.restrict (Set.Ioo 0 (h 0 a))).bind (fun t => history b j w (record a h t))

theorem history_eval (b a : I) (w : List I) (h : History I)
    {f : History I → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ u, f u ∂history g b a w h) = run g a w (hold b f) h := by
  induction w generalizing a h f with
  | nil =>
    rw [history,lintegral_map hf (measurable_record_at b h)]
    rfl
  | cons j w ih =>
    have hm : Measurable (history g b j w) := by
      refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
      have he : (fun u => history g b j w u s) =
          run g j w (hold b (s.indicator (fun _ => 1))) := by
        funext u
        rw [← ih j u (measurable_const.indicator hs),lintegral_indicator hs]
        simp
      rw [he]
      exact measurable_run _ _ _ (measurable_hold _ (measurable_const.indicator hs))
    rw [history,lintegral_smul_measure,Measure.lintegral_bind
      (μ := fun t => history g b j w (record a h t))
      (hm.comp (measurable_record_at a h)).aemeasurable hf.aemeasurable,run_cons]
    simp only [ih j _ hf,smul_eq_mul,hold]

def paths (a b : I) (h : History I) : Measure (History I) :=
  Measure.sum fun w : List I => if finish a w = b then history g b a w h else 0

theorem paths_eval (a b : I) (h : History I)
    {f : History I → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ u, f u ∂paths g a b h) =
      ∑' w, if finish a w = b then run g a w (hold b f) h else 0 := by
  rw [paths,lintegral_sum_measure]
  refine tsum_congr fun w => ?_
  split
  · exact history_eval g b a w h hf
  · exact lintegral_zero_measure _

variable [Fintype I]

theorem paths_stop (a b : I) (h : History I) {f : (I → ℝ) → ℝ} (hf : Continuous f) :
    (∫⁻ u, ENNReal.ofReal (f (u 0)) ∂paths g a b h) = integral g (stop b f) a h := by
  rw [paths_eval g a b h (f := fun u => ENNReal.ofReal (f (u 0))) ((hf.measurable.comp (measurable_pi_apply 0)).ennreal_ofReal)]
  exact tsum_congr fun w => (run_stop g a b w f h).symm

/-- All visited tables are between zero and the initial one. -/
theorem paths_bound (a b : I) {h : History I} (hh : 0 ≤ h 0) :
    ∀ᵐ u ∂paths g a b h, 0 ≤ u 0 ∧ u 0 ≤ h 0 := by
  let s := {u : History I | u 0 ∈ Set.Icc 0 (h 0)}ᶜ
  have hs : MeasurableSet s := (measurableSet_Icc.preimage (measurable_pi_apply 0)).compl
  suffices (paths g a b h) s = 0 from this
  rw [← lintegral_indicator_one hs,paths_eval g a b h (f := s.indicator 1) (measurable_const.indicator hs)]
  refine tsum_eq_zero_iff.mpr fun w => ?_
  split
  · refine le_antisymm ?_ bot_le
    rw [← run_zero g a w h]
    refine run_mono _ _ _ hh fun u hu hl _ _ => ?_
    refine le_trans (hold_mono b u (k := fun _ => 0) fun t ht => ?_) (hold_zero _ _).le
    exact le_of_eq (Set.indicator_of_notMem
      (show record b u t ∉ s from not_not.mpr
        ⟨record_nonneg hu ht.1.le,(record_le ht.2.le).trans hl⟩) _)
  · rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Walk
end
