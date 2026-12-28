module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Local
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Half-integer moment orders for a Gibbs update
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Posterior

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open QFTInfra.LatticeMaximalCorrelation (shift)
open StatisticalMechanics (move mem_move)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s k : ℕ}
  {X Y H : Observable} {A B C K p : ℝ}


open Displacement.Report (wall)
open StatisticalMechanics (updateLaw)
open Gap.Report (integral_free_update)

def power (k : ℕ) (X : Observable) : Observable := fun ω => (Real.sqrt |X ω|)^k

theorem power_nonneg (k : ℕ) (X : Observable) (ω : SpinConfiguration 2) :
    0 ≤ power k X ω := pow_nonneg (Real.sqrt_nonneg _) _

theorem power_twice (k : ℕ) (X : Observable) (ω : SpinConfiguration 2) :
    power (2*k) X ω = |X ω|^k := by
  rw [power, pow_mul, Real.sq_sqrt (abs_nonneg _)]

theorem power_bounded (hX : IsBoundedObservable X) (k : ℕ) :
    IsBoundedObservable (power k X) := by
  obtain ⟨hm,C,hC⟩ := hX
  refine ⟨(hm.abs.sqrt.pow_const _), (Real.sqrt C)^k, fun ω => ?_⟩
  rw [abs_of_nonneg (power_nonneg ..)]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (hC ω)) _

theorem Local.power (h : Local r X) (k : ℕ) : Local r (power k X) :=
  ⟨power_bounded h.bounded k, fun _ _ e =>
    congrArg (fun a : ℝ => (Real.sqrt |a|)^k) (h.depends e)⟩

theorem power_mul (k : ℕ) (c : ℝ) (X : Observable) :
    power k (c • X) = (Real.sqrt |c|)^k • power k X := by
  funext ω
  simp only [power, Pi.smul_apply, smul_eq_mul, abs_mul,
    Real.sqrt_mul (abs_nonneg _), mul_pow]

theorem power_rpow (k : ℕ) (X : Observable) (ω : SpinConfiguration 2) :
    power k X ω = |X ω|^((1/2:ℝ)*k) := by
  rw [power, Real.sqrt_eq_rpow, Real.rpow_mul_natCast (abs_nonneg _)]

theorem power_mean (hk : 2 ≤ k) (hX : IsBoundedObservable X)
    (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    (Real.sqrt |∫ ω, X ω ∂ν.toMeasure|)^k ≤ ∫ ω, power k X ω ∂ν.toMeasure := by
  have hk' : 1 ≤ (1/2:ℝ)*k := by
    have : (2:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hi : Integrable (fun ω => power k X ω) ν.toMeasure := (power_bounded hX k).integrable ν
  simp_rw [power_rpow] at hi ⊢
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (abs_nonneg _)]
  refine (Real.rpow_le_rpow (abs_nonneg _) abs_integral_le_integral_abs
    (by positivity : 0 ≤ (1/2:ℝ)*k)).trans ?_
  have hc : Continuous fun x : ℝ => x ^ ((1/2:ℝ)*k) :=
    continuous_id.rpow_const (fun _ => Or.inr (by positivity))
  exact (convexOn_rpow hk').map_integral_le hc.continuousOn isClosed_Ici
    (.of_forall fun _ => abs_nonneg _) (hX.integrable ν).abs hi

theorem power_gibbs (hk : 2 ≤ k) (hX : IsBoundedObservable X)
    (Λ : Finset Site) (ω : SpinConfiguration 2) :
    power k (gibbsAverage Λ X) ω ≤ gibbsAverage Λ (power k X) ω :=
  power_mean hk hX (updateLaw betaChi Λ ω)

theorem observable_update (hs : 0 < s) (hX : IsBoundedObservable X)
    (hH : IsBoundedObservable H) (he : DependsOn H (cubeWall s : Set Site)) :
    (∫ ω, wall s X ω * H ω ∂(freeCube s).toMeasure) =
      ∫ ω, X ω * H ω ∂(freeCube s).toMeasure := by
  exact (integral_free_update (freeCube_interior hs (Nat.sub_le s 1)) hX hH
    (he.mono fun _ hx => (Finset.mem_sdiff.mp hx).2)).symm

theorem power_wall (hk : 2 ≤ k) (hs : 0 < s) (hX : IsBoundedObservable X)
    (hH : IsBoundedObservable H) (he : DependsOn H (cubeWall s : Set Site)) (hn : ∀ ω, 0 ≤ H ω) :
    (∫ ω, power k (wall s X) ω * H ω ∂(freeCube s).toMeasure) ≤
      ∫ ω, power k X ω * H ω ∂(freeCube s).toMeasure := by
  rw [← observable_update hs (power_bounded hX k) hH he]
  exact integral_mono (((power_bounded (hX.gibbsAverage _) k).mul hH).integrable _)
    ((((power_bounded hX k).gibbsAverage _).mul hH).integrable _)
    fun ω => mul_le_mul_of_nonneg_right (power_gibbs hk hX _ ω) (hn ω)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Posterior
end
