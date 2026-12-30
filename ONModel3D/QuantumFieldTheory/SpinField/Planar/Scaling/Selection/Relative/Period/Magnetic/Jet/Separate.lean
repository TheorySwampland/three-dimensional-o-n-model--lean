module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Germ
public import UniqueCFT.Analysis.Rigidity.Approx.TaylorReading
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A weighted relation on the Taylor coefficients of a table can
be tested on a separating family of entries. A linear functional of
the scalar algebra turns the entire test into one vector identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Germ

open MvPowerSeries Module IsLocalRing
open UniqueCFT.Rigidity.Approx (taylor_read letter)
open Filter
open scoped Topology

variable {ι X A R : Type} [Fintype ι] [DecidableEq ι] [Fintype A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [CommRing R] [Algebra ℝ R] {N : ℕ} {φ : MvPowerSeries ι ℝ →ₐ[ℝ] R}
    {g : A → (ι → ℝ) → X} {v : A → R}

private def probe (φ : MvPowerSeries ι ℝ →ₐ[ℝ] R) (N : ℕ) (μ : Dual ℝ R)
    (u : (ι → ℝ) → X) (t : R) : X :=
  ∑ n ∈ Finset.range (N+1), ∑ w : Fin n → ι,
    μ ((∏ i, φ (MvPowerSeries.X (w i))) * t) • Direction.divided u 0 n (letter w)

private theorem probe_eval (hφ : maximalIdeal (MvPowerSeries ι ℝ)^(N+1) ≤
    RingHom.ker φ.toRingHom) (μ : Dual ℝ R) {u : (ι → ℝ) → X} (hu : AnalyticAt ℝ u 0)
    (t : R) (L : X →L[ℝ] ℝ) :
    L (probe φ N μ u t) = μ (φ (formal (L ∘ u)) * t) := by
  rw [linear hu,taylor_read φ hφ]
  simp only [probe,map_sum,Finset.sum_mul,map_smul,smul_eq_mul,
    ContinuousLinearMap.compFormalMultilinearSeries_apply']
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun w _ => ?_
  rw [mul_assoc,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

theorem separate {Ω : Type} {C : Ω → X →L[ℝ] ℝ}
    (hC : ∀ x, (∀ c, C c x = 0) → x = 0)
    (hφ : maximalIdeal (MvPowerSeries ι ℝ)^(N+1) ≤ RingHom.ker φ.toRingHom)
    (hg : ∀ a, AnalyticAt ℝ (g a) 0)
    (h : ∀ c, ∑ a, φ (formal (C c ∘ g a)) * v a = 0) (L : X →L[ℝ] ℝ) :
    ∑ a, φ (formal (L ∘ g a)) * v a = 0 := by
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro μ
  let x := ∑ a, probe φ N μ (g a) (v a)
  have he (K : X →L[ℝ] ℝ) : K x = μ (∑ a, φ (formal (K ∘ g a)) * v a) := by
    simp only [x,map_sum]
    exact Finset.sum_congr rfl fun a _ => probe_eval hφ μ (hg a) (v a) K
  have hx : x = 0 := hC x fun c => by rw [he,h,map_zero]
  rw [← he,hx,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Germ
end
