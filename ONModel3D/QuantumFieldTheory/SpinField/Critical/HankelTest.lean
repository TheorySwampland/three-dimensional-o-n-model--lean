module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ModeTest
public import NonzeroQFT.HankelSpectrum

/-! One common full-measure set for all finite Hankel forms. First use
countable dense families of weights for each fixed matrix size and
choice of shifts, then extend the inequalities by continuity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive)

theorem hankel_ae_of_finite {X : Type} [MeasurableSpace X] {μ : Measure X}
    {a : X → ℕ → ℝ}
    (h : ∀ (k : ℕ) (d : Fin k → ℕ) (n : ℕ) (c : Fin k → ℝ),
      ∀ᵐ x ∂μ, 0 ≤ ∑ i, ∑ j, c i * c j * a x (n + d i + d j)) :
    ∀ᵐ x ∂μ, HankelPositive (a x) := by
  have ha : ∀ᵐ x ∂μ, ∀ (k : ℕ) (d : Fin k → ℕ) (n : ℕ) (c : Fin k → ℝ),
      0 ≤ ∑ i, ∑ j, c i * c j * a x (n + d i + d j) := by
    refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun d => ae_all_iff.mpr fun n => ?_
    obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense (Fin k → ℝ)
    filter_upwards [(ae_ball_iff hD).mpr (fun c _ => h k d n c)] with x hx c
    have hc : Continuous fun b : Fin k → ℝ =>
        ∑ i, ∑ j, b i * b j * a x (n + d i + d j) := by fun_prop
    exact hd.induction hx (isClosed_le continuous_const hc) c
  filter_upwards [ha] with x hx I inst d c n
  let e := (Fintype.equivFin I).symm
  have ht := hx _ (d ∘ e) n (c ∘ e)
  rw [← e.sum_comp]
  refine ht.trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  exact e.sum_comp (fun j => c (e i) * c j * a x (n + d (e i) + d j))

theorem hankel_ae_of_mode_tests {d : Type} [Fintype d]
    {μ : Measure (UnitAddTorus d)} [IsFiniteMeasure μ]
    {a : UnitAddTorus d → ℕ → ℝ} (hi : ∀ n, Integrable (fun q => a q n) μ)
    (h : ∀ P ∈ modeSpan d, HankelPositive (fun n => ∫ q, ‖P q‖^2 * a q n ∂μ)) :
    ∀ᵐ q ∂μ, HankelPositive (a q) := by
  apply hankel_ae_of_finite
  intro k u n c
  let X (i j : Fin k) (q : UnitAddTorus d) := c i * c j * a q (n + u i + u j)
  have hX (i j) : Integrable (X i j) μ := (hi _).const_mul _
  apply ae_nonneg_of_mode_tests (integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => hX i j)
  intro P hP
  have hY (i j : Fin k) : Integrable (fun q => ‖P q‖^2 * X i j q) μ := by
    refine (hX i j).bdd_mul (P.continuous.norm.pow 2).aestronglyMeasurable
      (c := ‖P‖^2) (Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (P.norm_coe_le_norm q) 2
  refine (h P hP _ u c n).trans_eq ?_
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hY i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hY i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_left_comm _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
