module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Weak.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Weak.Exponential
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Limit

/-!
# The exponential of a spin overlap

The independent copies give the square of each magnetic moment.
The Wick comparison is applied before summing over placements.
Coordinates may repeat and the two colors are kept separate.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White

open Critical NonGaussian NonGaussian.Pairing MeasureTheory Filter
open scoped Topology

namespace Weak


variable {I : Type} [Fintype I] (u : I → Site) (c : I → Fin 2)
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {D t : ℝ}

def replica (p : SpinConfiguration 2 × SpinConfiguration 2) : ℝ :=
  ∑ i, (p.1 (u i)).val (c i) * (p.2 (u i)).val (c i)

def covariance (ν : ProbabilityMeasure (SpinConfiguration 2)) (i j : I) : ℝ :=
  if c i = c j then twoPoint ν (u j - u i) / 2 else 0

theorem continuous_replica : Continuous (replica u c) :=
  continuous_finsetSum _ fun i _ =>
    ((Fold.continuous_leg (c i) (u i)).comp continuous_fst).mul
      ((Fold.continuous_leg (c i) (u i)).comp continuous_snd)

theorem powers (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ) :
    (∫ p, replica u c p ^ n ∂ν.toMeasure.prod ν.toMeasure) =
      ∑ w : Fin n → I, spinMoment ν (fun k => c (w k)) (fun k => u (w k)) ^ 2 := by
  let F (w : Fin n → I) (σ : SpinConfiguration 2) := ∏ k, (σ (u (w k))).val (c (w k))
  have hf (w) : Continuous (F w) :=
    continuous_spinProduct (N := 2) (fun k => c (w k)) (fun k => u (w k))
  have he (p : SpinConfiguration 2 × SpinConfiguration 2) :
      replica u c p ^ n = ∑ w, F w p.1 * F w p.2 := by
    simp only [replica, Fintype.sum_pow, Finset.prod_mul_distrib, F]
  simp_rw [he]
  have hi (w : Fin n → I) : Integrable
      (fun p : SpinConfiguration 2 × SpinConfiguration 2 => F w p.1 * F w p.2)
      (ν.toMeasure.prod ν.toMeasure) :=
    (((hf w).comp continuous_fst).mul ((hf w).comp continuous_snd))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integral_finsetSum Finset.univ (fun w _ => hi w)).trans ?_
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [sq]
  exact integral_prod_mul (F w) (F w)

theorem power_le [Nonempty I] (hν : IsFreeBoundaryState betaChi ν)
    (hD : 0 ≤ D) (hK : (∑ i, ∑ j, covariance u c ν i j ^ 2) ≤ D^2) (n : ℕ) :
    (∫ p, replica u c p ^ n ∂ν.toMeasure.prod ν.toMeasure) ≤ n.factorial * D^n := by
  rw [powers]
  refine le_trans (Finset.sum_le_sum fun w _ => ?_) (square_bound _ hD hK n)
  have h := spinMoment_bound hν (fun k => c (w k)) (fun k => u (w k))
  exact pow_le_pow_left₀ h.1 h.2 2

theorem replica_exp [Nonempty I] (hν : IsFreeBoundaryState betaChi ν)
    (hD : 0 ≤ D) (hK : (∑ i, ∑ j, covariance u c ν i j ^ 2) ≤ D^2)
    (ht : 0 ≤ t) (hd : t * D ≤ 1/2) :
    (∫ p, Real.exp (t * replica u c p) ∂ν.toMeasure.prod ν.toMeasure) ≤ 2 :=
  exponential (continuous_replica u c) ht hD hd (power_le u c hν hD hK)

end Weak

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White
end
