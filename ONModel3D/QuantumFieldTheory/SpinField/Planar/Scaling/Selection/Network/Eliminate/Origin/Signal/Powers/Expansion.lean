module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal.Powers.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Noise.Power
import Mathlib.LinearAlgebra.StdBasis

/-! Powers of arbitrary linear readings follow from the ordered
coordinate moments by a finite expansion. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal

open Filter MeasureTheory Stress.Fixed
open scoped Topology

variable {m : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {P : ℕ → Observable} {Y : ℕ → SpinConfiguration 2 → (Fin m → ℝ)}

theorem powers_of_monomials (hP : ∀ i, IsBoundedObservable (P i)) (hY : ∀ i, Continuous (Y i))
    (h : ∀ (r : ℕ) (b : Fin r → Fin m),
      Tendsto (fun i => ∫ σ, P i σ * (∏ j, Y i σ (b j)) ∂ν.toMeasure) atTop (𝓝 0)) :
    Gap.Report.Powers ν P Y := by
  intro L r
  let e := Pi.basisFun ℝ (Fin m)
  let c (b : Fin r → Fin m) : ℝ := ∏ j, L (e (b j))
  have hlin (y : Fin m → ℝ) : L y = ∑ j, L (e j) * y j := by
    calc
      L y = L (∑ j, y j • e j) := congrArg L (by
        simpa only [e, Pi.basisFun_repr] using (e.sum_repr y).symm)
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  have he (y : Fin m → ℝ) :
      L y ^ r = ∑ b : Fin r → Fin m, c b * ∏ j, y (b j) := by
    rw [hlin y, ← Fin.prod_const]
    simp only [Fintype.prod_sum, Finset.prod_mul_distrib, c]
  have hh := tendsto_finsetSum Finset.univ (fun b _ => (h r b).const_mul (c b))
  simp only [mul_zero, Finset.sum_const_zero] at hh
  refine hh.congr fun i => ?_
  let F (b : Fin r → Fin m) (σ : SpinConfiguration 2) : ℝ :=
    c b * (P i σ * ∏ j, Y i σ (b j))
  have hF (b : Fin r → Fin m) : Integrable (F b) ν.toMeasure := by
    have hb : IsBoundedObservable (fun σ => ∏ j, Y i σ (b j)) :=
      .of_continuous (continuous_finsetProd _ fun j _ => (continuous_apply (b j)).comp (hY i))
    exact (((hP i).mul hb).smul (c b)).integrable ν
  calc
    _ = ∑ b, ∫ σ, F b σ ∂ν.toMeasure := by
      refine Finset.sum_congr rfl fun b _ => ?_
      exact (integral_const_mul _ _).symm
    _ = ∫ σ, (∑ b, F b σ) ∂ν.toMeasure := (integral_finsetSum _ fun b _ => hF b).symm
    _ = _ := by
      apply integral_congr_ae
      exact .of_forall fun σ => by
        change (∑ b, F b σ) = P i σ * L (Y i σ)^r
        rw [he, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => mul_left_comm (c b) (P i σ) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal
