module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Motion.Loss
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Terminal.Price

/-! Motion of an odd pair to a fixed larger separation. The displacement
supplies the spatial ratio, and the remaining reflection norm uses only
the singly odd magnetic estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic

open MeasureTheory Filter QuantumFieldTheory.SpinField
open Planar.Stress.Fixed.Construction.Displacement
open Planar.Stress.Fixed.Construction.Displacement.Fold
open Planar.Scaling.Thermal.Detect (Row)

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  [NonGaussian.IsBoundaryPhase β]

private theorem larger {M : ℝ} {r k s : ℕ} (hν : Row β ν)
    (hM : Direction.Growth ν M) (hr : 0 < r) (hk : 0 < k) (hs : 2 ≤ s) :
    Direction.weight ν false (k*r) (s/2) ≤
      M * (3:ℝ)^(7/4:ℝ) * (M * (k:ℝ)^(7/4:ℝ)) * Direction.weight ν false r s := by
  have hp : 0 < s/2 := by omega
  have ht : (s:ℝ)/(s/2:ℕ) ≤ 3 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hp : 0 < ((s/2:ℕ):ℝ))]
    exact_mod_cast (show s ≤ 3*(s/2) by omega)
  have hm := hM.pos
  refine (hM.bound false (k*r) (s/2) s hp (by omega)).trans ?_
  rw [mul_assoc (M * (3:ℝ)^(7/4:ℝ))]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) ht (by norm_num)) hm.le)
    (Terminal.enlarge hν.free hM hr hk s) (Direction.weight_nonneg ..) (by positivity)

/-- The cost of separating the windows is bounded by the doubly odd
weight for every fixed enlargement and all degrees in a fixed finite range. -/
theorem motion (hν : Row β ν) (ha : Determinant.AxialPower β)
    (ho : Direction.MirrorPower β ν false) : Motion ν := by
  intro n z hz
  obtain ⟨K,hK,h⟩ := Motion.cost hν ho n
  obtain ⟨M,hM⟩ := Direction.growth hν.free ha
  let k := output z
  have hk : 0 < k := by
    have h₁ := height_lower hz 1
    have h₂ := height_output z 1
    unfold k
    omega
  have ht : Tendsto (fun r => k*r) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun r => Nat.le_mul_of_pos_left r hk) tendsto_id
  let C := M * (3:ℝ)^(7/4:ℝ) * (M * (k:ℝ)^(7/4:ℝ))
  refine ⟨8*k, (4 + 2*fee n 1) * (3*rate*k) * (K*C), ?_⟩
  filter_upwards [ht.eventually h, eventually_ge_atTop 1] with r hcost hr s hs a b h₁ h₂ hodd
  have hs' : 8*(k*r) ≤ s := by rwa [← mul_assoc]
  have hx := height_lower hz r
  have hy : height z r + 16*height z r = k*r := height_output z r
  have hi := hcost (3*r) s (by omega) hs'
  have hB := mul_nonneg hK.le (Direction.weight_nonneg ν false (k*r) (s/2))
  refine (Motion.loss hν hi hB (by omega) (by omega : 2*(3*r) ≤ 16*height z r)
    (by omega) hs' h₁ h₂ hodd).trans (add_le_add le_rfl ?_)
  have hm := larger hν hM hr hk (by omega : 2 ≤ s)
  have ht' := rate_pos
  have hf := fee_pos n 1
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hK.le)
    (by positivity : 0 ≤ (4 + 2*fee n 1) * (3*rate*(k*r:ℕ)/s))).trans_eq ?_
  rw [Nat.cast_mul, show Direction.weight ν true r s =
    (r:ℝ)/s * Direction.weight ν false r s by simp [Direction.weight]]
  unfold C
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic
end
