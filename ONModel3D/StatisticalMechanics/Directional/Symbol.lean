module

public import ONModel3D.StatisticalMechanics.Directional.Information
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-! The one-site probability kernel and the law of a finite word given
the spins, ising-ii/random.md, lines 11, 32 and 112–114. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel

open MeasureTheory

variable {N : ℕ+} {β : ℝ} (M : Channel N β)

def symbol (x : Spin N) : ProbabilityMeasure M.Letter := by
  refine ⟨Measure.sum (fun a => ENNReal.ofReal (M.prob x a) • Measure.dirac a), ⟨?_⟩⟩
  simp only [Measure.sum_apply _ MeasurableSet.univ, smul_apply, measure_univ,
    smul_eq_mul, mul_one, tsum_fintype]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => (M.prob_pos x a).le), M.prob_sum,
    ENNReal.ofReal_one]

theorem letter_singleton (a : M.Letter) : MeasurableSet ({a} : Set M.Letter) := by
  have hd (b : Dir N) : MeasurableSet ({b} : Set (Dir N)) := by
    cases b with
    | inl q =>
      simpa only [Set.image_singleton] using
        (measurableSet_singleton q).inl_image (β := Fin N → Bool)
    | inr q =>
      simpa only [Set.image_singleton] using
        (measurableSet_singleton q).inr_image (α := Fin N × Bool)
  simpa only [Set.singleton_prod_singleton] using (hd a.1).prod (measurableSet_singleton a.2)

theorem symbol_singleton (x : Spin N) (a : M.Letter) :
    (M.symbol x).toMeasure {a} = ENNReal.ofReal (M.prob x a) := by
  change (Measure.sum fun b => ENNReal.ofReal (M.prob x b) • Measure.dirac b) {a} = _
  classical
  simp [Measure.dirac_apply' _ (M.letter_singleton a), Set.indicator_apply]

theorem symbol_real (x : Spin N) (a : M.Letter) :
    (M.symbol x).toMeasure.real {a} = M.prob x a := by
  rw [measureReal_def, M.symbol_singleton, ENNReal.toReal_ofReal (M.prob_pos _ _).le]

theorem symbol_measurable : Measurable (fun x => (M.symbol x).toMeasure) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  change Measurable (fun x =>
    (Measure.sum fun a => ENNReal.ofReal (M.prob x a) • Measure.dirac a) s)
  simp only [Measure.sum_apply _ hs, smul_apply, smul_eq_mul, tsum_fintype]
  exact Finset.measurable_fun_sum _ fun a _ =>
    (M.continuous_prob a).measurable.ennreal_ofReal.mul_const _

theorem symbol_pi (B : Finset Site) (σ : SpinConfiguration N) (u : M.Word B) :
    (Measure.pi (fun i : ↥B => (M.symbol (σ i.val)).toMeasure)) {u} =
      ENNReal.ofReal (M.likelihood B (M.extend B u) σ) := by
  rw [Measure.pi_singleton, M.likelihood_extend]
  unfold draw
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => (M.prob_pos (σ i.val) (u i)).le)]
  exact Finset.prod_congr rfl fun i _ => M.symbol_singleton _ _

end QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel
end
