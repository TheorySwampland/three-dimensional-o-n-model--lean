module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Root

/-!
# Increasing a common moment order by one half

Each reading has its own positive allowance. The maximum normalized
moment and the absolute sum share one probability space, so their
expectations suffice to increase every order at once.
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


variable {ι : Type} [Fintype ι]

private theorem split_power {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z)
    (hk : 2 ≤ k) (hk' : k ≤ 12) :
    a^(k-1)*z ≤ a^k + 1 + z^12 := by
  rcases le_total z a with h | h
  · have hp := mul_le_mul_of_nonneg_left h (pow_nonneg ha (k-1))
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)] at hp
    linarith only [hp, pow_nonneg hz 12]
  · have hp := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h (k-1)) hz
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)] at hp
    rcases le_total z 1 with hl | hl
    · linarith only [hp, (show z^k ≤ 1 from pow_le_one₀ hz hl), pow_nonneg ha k, pow_nonneg hz 12]
    · linarith only [hp, pow_le_pow_right₀ hl hk', pow_nonneg ha k]

theorem increase [Nonempty ι] {d z : ι → ℝ}
    (hk : 2 ≤ k) (hk' : k ≤ 12) (hd : ∀ i, 0 < d i)
    (ha : ∀ i, (Real.sqrt |(d i)⁻¹ * z i|)^k ≤ A) (hz : (∑ i, |z i|)^12 ≤ B) :
    ∑ i, d i * (Real.sqrt |(d i)⁻¹ * z i|)^(k+1) ≤ A + 1 + B := by
  let v (i) := Real.sqrt |(d i)⁻¹ * z i|
  let Z := ∑ i, |z i|
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  have hn : 0 ≤ Z := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine le_trans ?_ ((split_power (show 0 ≤ v j from Real.sqrt_nonneg _) hn hk hk').trans
    (add_le_add (add_le_add (ha j) le_rfl) hz))
  unfold Z
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hp : d i * (v i)^2 = |z i| := by
    unfold v
    rw [Real.sq_sqrt (abs_nonneg _), abs_mul,
      abs_of_pos (inv_pos.mpr (hd i)), mul_inv_cancel_left₀ (hd i).ne']
  calc
    _ = (v i)^(k-1) * (d i * (v i)^2) := by
      rw [show k+1 = k-1+2 by omega, pow_add]; unfold v; ring
    _ ≤ _ := by
      rw [hp]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hj i hi) _)
        (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Posterior
end
