module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Wall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A vacuum expectation of separated local readings and one bounded distant
test is at most the product of the predictions of the readings, with one
fixed constant for each of them. The number of readings is arbitrary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open MeasureTheory StatisticalMechanics NonGaussian Stress.Fixed
open Stress.Fixed.Construction Stress.Fixed.Construction.WallGate.Door

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem word_bound (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : Type) [Fintype L] (s : ℕ), 1 ≤ s →
      ∀ (x : L → Site) (Z : L → Observable) (H : Observable) (K : ℝ),
        (Pairwise fun i j => 32 * (s : ℝ) ≤ ‖x i - x j‖) →
        (∀ i, Continuous (Z i)) → (∀ i, DependsOn (Z i) (box s : Set Site)) →
        (∀ i, Far s (x i) H) → Continuous H → (∀ σ, |H σ| ≤ K) →
        |∫ σ, (∏ i, Z i (shift (x i) σ)) * H σ ∂ν.toMeasure| ≤
          K * ∏ i, C * prediction (Z i) s := by
  obtain ⟨P,hP,h₁⟩ := replace_family hν ht
  obtain ⟨Q,hQ,h₂⟩ := bundle hν ht (show (0:ℝ) < 32 by norm_num)
  refine ⟨P*Q,mul_pos hP hQ,?_⟩
  intro L _ s hs x Z H K hx hZ hz hf hH hK
  have hK₀ : 0 ≤ K := (abs_nonneg _).trans (hK (exterior 0))
  have hp (i : L) : 0 ≤ prediction (Z i) s := by
    rw [prediction_wall (hZ i).measurable]
    exact integral_nonneg fun _ => abs_nonneg _
  have hc : Continuous fun σ => ∏ i, factor ν (localCut s (x i)) σ :=
    continuous_finsetProd _ fun i _ => continuous_factor _ _
  have hn (σ) : 0 ≤ ∏ i, factor ν (localCut s (x i)) σ :=
    Finset.prod_nonneg fun i _ => (factor_pos _ _ _).le
  have hb := h₂ Empty L s s hs le_rfl (fun k => k.elim) (fun k => k.elim) x (fun k => k.elim)
    (fun k => k.elim) (fun k => k.elim) hx (fun k => k.elim)
  simp only [Finset.univ_eq_empty,Finset.prod_empty,mul_one,Fintype.card_sum,Fintype.card_empty,
    add_zero] at hb
  have hm : (∫ σ, (∏ i, factor ν (localCut s (x i)) σ) * |H σ| ∂ν.toMeasure) ≤
      K * Q ^ Fintype.card L := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hK₀)
    rw [← integral_const_mul]
    refine integral_mono ((IsBoundedObservable.of_continuous (hc.fun_mul hH.abs)).integrable ν)
      ((IsBoundedObservable.of_continuous (hc.const_mul K)).integrable ν) fun σ => ?_
    exact (mul_le_mul_of_nonneg_left (hK σ) (hn σ)).trans_eq (mul_comm _ _)
  refine (h₁ L s hs x Z H hx hZ hz hf).trans ?_
  refine (mul_le_mul_of_nonneg_left hm (mul_nonneg (pow_nonneg hP.le _)
    (Finset.prod_nonneg fun i _ => hp i))).trans_eq ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,mul_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
