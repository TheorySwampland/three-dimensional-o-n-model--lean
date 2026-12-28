module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Moment
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A central difference controlled by the excess free partition ratio

Taking square roots cancels the common zero-background cost. The
derivative of the resulting antisymmetric difference is exactly the
conditional current, including every boundary term.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open StatisticalMechanics PhaseDiagram
open scoped InnerProductSpace

variable {Λ Ω : Finset Site} {S : Finset LatticeBond} {d : LatticeBond → ℝ} {C : ℝ}

def alignedRatio (Λ : Finset Site) (S : Finset LatticeBond) (d : LatticeBond → ℝ)
    (t : ℝ) : ℝ :=
  let q := XY.bondCharge Λ
  let A := fun _ : ↥(incidentBonds Λ) => betaChi
  XY.partition q A (turn (XY.cut S d Λ) t) / XY.partition q A 1

def density (Λ : Finset Site) (S : Finset LatticeBond) (d : LatticeBond → ℝ)
    (t : ℝ) : Observable :=
  gibbsAverage Λ (ratio S d t)

def contrast (Λ : Finset Site) (S : Finset LatticeBond) (d : LatticeBond → ℝ)
    (t : ℝ) : Observable :=
  fun σ => Real.sqrt (density Λ S d t σ) - Real.sqrt (density Λ S d (-t) σ)

theorem density_continuous (Λ : Finset Site) (S : Finset LatticeBond)
    (d : LatticeBond → ℝ) (t : ℝ) : Continuous (density Λ S d t) :=
  update_continuous (continuous_ratio S d t) Λ

theorem contrast_continuous (Λ : Finset Site) (S : Finset LatticeBond)
    (d : LatticeBond → ℝ) (t : ℝ) : Continuous (contrast Λ S d t) :=
  (density_continuous _ _ _ _).sqrt.sub (density_continuous _ _ _ _).sqrt

theorem density_pos (hS : S ⊆ incidentBonds Λ) (d : LatticeBond → ℝ) (t : ℝ)
    (σ : SpinConfiguration 2) : 0 < density Λ S d t σ := by
  rw [density, update_ratio hS]
  exact div_pos (XY.partition_pos _ _ _) (XY.partition_pos _ _ _)

theorem density_zero (hS : S ⊆ incidentBonds Λ) (d : LatticeBond → ℝ)
    (σ : SpinConfiguration 2) : density Λ S d 0 σ = 1 := by
  rw [density, update_ratio hS, turn_zero, mul_one, div_self (XY.partition_pos _ _ _).ne']

theorem density_deriv (hS : S ⊆ incidentBonds Λ) (d : LatticeBond → ℝ)
    (σ : SpinConfiguration 2) :
    HasDerivAt (fun t => density Λ S d t σ) (gibbsAverage Λ (probe S d) σ) 0 := by
  rw [update_probe hS]
  simp only [density, update_ratio hS]
  have hd := (partition_turn (XY.bondCharge Λ) (fun _ => betaChi) (XY.cut S d Λ)
    (XY.bondPhase Λ σ) 0).div_const
      (XY.partition (XY.bondCharge Λ) (fun _ => betaChi) (XY.bondPhase Λ σ))
  simpa only [turn_zero, mul_one] using! hd

theorem contrast_slope (hS : S ⊆ incidentBonds Λ) (d : LatticeBond → ℝ)
    (σ : SpinConfiguration 2) :
    Tendsto (fun t => (contrast Λ S d t σ / t)^2) (𝓝[≠] 0)
      (𝓝 ((gibbsAverage Λ (probe S d) σ)^2)) := by
  have hd := (density_deriv hS d σ).sqrt (density_pos hS d 0 σ).ne'
  rw [density_zero hS, Real.sqrt_one, mul_one] at hd
  have hd' := hd
  rw [show (0:ℝ) = -0 by simp] at hd'
  have hn := hd'.comp 0 ((hasDerivAt_id' (0:ℝ)).neg)
  have hh : HasDerivAt (fun t => contrast Λ S d t σ) (gibbsAverage Λ (probe S d) σ) 0 :=
    (hd.sub hn).congr_deriv (by ring)
  simpa only [contrast, neg_zero, sub_self, sub_zero, zero_add, smul_eq_mul, inv_mul_eq_div] using!
    (hasDerivAt_iff_tendsto_slope_zero.mp hh).pow 2

theorem contrast_sq_le (hS : S ⊆ incidentBonds Λ) (d : LatticeBond → ℝ)
    (t : ℝ) (σ : SpinConfiguration 2) :
    (contrast Λ S d t σ)^2 ≤
      density Λ S d t σ + density Λ S d (-t) σ - 2 * alignedRatio Λ S d t := by
  have hp := density_pos hS d t σ
  have hm := density_pos hS d (-t) σ
  have he : alignedRatio Λ S d t ≤
      Real.sqrt (density Λ S d t σ) * Real.sqrt (density Λ S d (-t) σ) := by
    rw [← Real.sqrt_mul hp.le]
    apply Real.le_sqrt_of_sq_le
    rw [alignedRatio, density, density, update_ratio hS, update_ratio hS]
    have hinv : turn (XY.cut S d Λ) (-t) = (turn (XY.cut S d Λ) t)⁻¹ := by
      funext e
      simp [turn, neg_mul]
    dsimp only
    rw [hinv, div_pow, div_mul_div_comm, ← sq, ← div_eq_mul_inv,
      div_le_div_iff₀ (pow_pos (XY.partition_pos _ _ _) 2) (pow_pos (XY.partition_pos _ _ _) 2),
      ← mul_pow]
    exact (opposite (XY.bondCharge Λ) (fun _ => NonGaussian.Threshold.betaChi_pos.le)
      (turn (XY.cut S d Λ) t) (XY.bondPhase Λ σ)).trans_eq (mul_comm _ _)
  rw [contrast, sub_sq, Real.sq_sqrt hp.le, Real.sq_sqrt hm.le]
  linarith only [he]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end
