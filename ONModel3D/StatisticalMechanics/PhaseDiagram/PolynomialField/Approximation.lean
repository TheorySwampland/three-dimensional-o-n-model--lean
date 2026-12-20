module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Truncation
public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.WeightLimit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Source

/-! Take the feature cutoff to infinity at fixed torus and fixed label.
The positive part of the untwisted kernel makes the logarithmic
denominator uniformly nonzero. See embedding/polynomial.md, lines 67–87. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace PolynomialField

open QuantumFieldTheory.SpinField.Critical.Tail

variable {N : ℕ+} {d k : ℕ} {β δ C : ℝ}

theorem tendsto_approx (β C : ℝ) (p : Fin d → Fin N) (u : ℝ) (x y : Spin N) :
    Tendsto (fun M => approx β C p M u x y) atTop
      (𝓝 (sourceKernel β C (monomial p) u x y)) := by
  have ht := tendsto_partialKernel β x y
  have ht' := ht.comp (tendsto_add_atTop_nat d)
  have hr := (ht.const_mul (monomial p x - monomial p y)).div ht' (Real.exp_pos _).ne'
  rw [mul_div_cancel_right₀ _ (Real.exp_pos _).ne'] at hr
  exact ht'.mul (((hr.const_mul u).sub_const (C*u^2/2)).rexp)

theorem eventually_continuous_approx (hβ : 0 < β) (C : ℝ) (p : Fin d → Fin N) :
    ∀ᶠ M in atTop, ∀ u, Continuous (Function.uncurry (approx β C p M u)) := by
  filter_upwards [(tendsto_add_atTop_nat d).eventually (eventually_partialKernel_ge N hβ)]
    with M hM u
  let A := Layer.partialKernel β (spinCoordinate N)
  have hc (m : ℕ) : Continuous (fun z : Spin N × Spin N => A m z.1 z.2) :=
    (A m).continuous_uncurry_of_continuous
  have hn (z : Spin N × Spin N) : A (M+d) z.1 z.2 ≠ 0 :=
    ((half_pos (Real.exp_pos _)).trans_le (hM z.1 z.2)).ne'
  have hq : Continuous (fun z : Spin N × Spin N => monomial p z.1 - monomial p z.2) :=
    ((continuous_monomial p).comp continuous_fst).sub ((continuous_monomial p).comp continuous_snd)
  exact (hc (M+d)).mul
    (((((hq.mul (hc M)).div (hc (M+d)) hn).const_mul u).sub continuous_const).rexp)

theorem tendsto_partition_shifted_zero (hβ : 0 < β) (δ : ℝ) (p : Fin d → Fin N) (k : ℕ) :
    Tendsto (fun M => partition (shiftedKernel β δ p M) (0 : DyadicTorus k → ℝ))
      atTop (𝓝 (torusPartition N β (dyadicProjection k))) := by
  let A (M : ℕ) := Layer.partialKernel β (spinCoordinate N) (M+d)
  have he (M : ℕ) : partition (shiftedKernel β δ p M) (0 : DyadicTorus k → ℝ) =
      partition (fun _ x y => A M x y) (0 : DyadicTorus k → ℝ) := by
    simp only [partition,weight,Pi.zero_apply,sub_self,shiftedKernel_zero hβ,A]
  simp_rw [he]
  rw [← partition_bond]
  refine tendsto_partition _ (Eventually.of_forall fun M _ =>
    (A M).continuous_uncurry_of_continuous) (fun _ x y => ?_) (fun _ => Real.exp β)
      (Eventually.of_forall fun M _ x y => abs_partialKernel_le hβ _ x y)
  exact (tendsto_partialKernel β x y).comp (tendsto_add_atTop_nat d)

theorem exists_partition_bound (hβ : 0 < β) (p : Fin d → Fin N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k : ℕ} (g : DyadicTorus k → ℝ),
      partition (sourceKernel β C (monomial p)) g ≤ torusPartition N β (dyadicProjection k) := by
  obtain ⟨δ,C,hδ,hC,hM⟩ := exists_twist_parameters hβ p
  refine ⟨C,hC,?_⟩
  intro k g
  have hc := eventually_continuous_approx hβ C p
  have ha : ∀ᶠ M in atTop, ∀ u x y, |approx β C p M u x y| ≤ Real.exp β := by
    filter_upwards [hM] with M hm u x y
    rw [abs_of_nonneg (hm u x y).1]
    exact (hm u x y).2.trans (shiftedKernel_le hβ hδ p M u x y)
  have ht := tendsto_partition g hc (tendsto_approx β C p) (fun _ => Real.exp β) ha
  refine le_of_tendsto_of_tendsto ht (tendsto_partition_shifted_zero hβ δ p k) ?_
  filter_upwards [hM,hc] with M hm hcont
  have he := shiftedKernel_pair hδ β p M
  exact (partition_mono g hcont (continuous_of_pairing _ he) (fun u x y => (hm u x y).1)
    (fun u x y => (hm u x y).2)).trans (partition_le _ he g)

end PolynomialField

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
