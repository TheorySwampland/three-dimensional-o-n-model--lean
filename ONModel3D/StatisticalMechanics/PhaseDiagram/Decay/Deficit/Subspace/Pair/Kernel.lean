module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Thin.Scale
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.First.Factor
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Box

/-! Normalized covariance and its off-diagonal pointwise bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset MeasureTheory Terminal Table.Partition
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)

variable {N : ℕ+} {β η B C : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {R d : ℕ} {p : ℤ} {S : Finset Site} {x y : Site}

/-- Covariance of the normalized amplitudes. -/
def covariance (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (x y : Site) : ℝ := link ν.toMeasure (amp i j x) (amp i j y) / unit i j ν R

theorem pair_eq (h : Setting β ν i j) (hR : 1 ≤ R) (x : Fin 2 → ↥S) :
    zero i j ν R S x = covariance i j ν R (x 0).val (x 1).val := by
  rw [zero, joint_pair (Mirror.state_one ν)]
  unfold state scaled covariance link
  simp_rw [div_mul_div_comm, ← sq, Real.sq_sqrt (unit_pos h hR).le, integral_div,
    div_mul_div_comm, ← sq, Real.sq_sqrt (unit_pos h hR).le, sub_div]

theorem cov_nonneg (h : Setting β ν i j) (hR : 1 ≤ R) (x y : Site) :
    0 ≤ covariance i j ν R x y :=
  div_nonneg (Screen.link_signal_nonneg h (S := {x,y}) ⟨x,by simp⟩ ⟨y,by simp⟩)
    (unit_pos h hR).le

theorem cov_symm (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (R : ℕ) (x y : Site) : covariance i j ν R x y = covariance i j ν R y x := by
  rw [covariance, covariance, Source.link_comm ν]

/-- The scale power of the integrated covariance. -/
def gain (R : ℕ) (η : ℝ) (d : ℕ) : ℝ := ((d:ℝ)/R)^(1-2*η)

theorem gain_nonneg : 0 ≤ gain R η d := by unfold gain; positivity

theorem cov_power (hR : 1 ≤ R) (hd : 1 ≤ d) (A η : ℝ) :
    A * (((4*R:ℕ):ℝ)/d)^(2+2*η) / (R:ℝ)^3 =
      A * 4^(2+2*η) * gain R η d / (d:ℝ)^3 := by
  have hr : (0:ℝ) < R := Nat.cast_pos.mpr hR
  have hv : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hg : gain R η d = ((R:ℝ)/d)^(2+2*η) / ((R:ℝ)/d)^3 := by
    unfold gain
    rw [← inv_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      ← Real.rpow_natCast _ 3, ← Real.rpow_sub (by positivity)]
    push_cast
    congr 1
    ring
  rw [hg, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc (4:ℝ), Real.mul_rpow (by norm_num)
    (by positivity)]
  field_simp

theorem cov_point (h : Setting β ν i j) (hR : 1 ≤ R) (hη : 0 < η) (hB : 0 < B)
    (hp : ∀ z : Site, 1 ≤ radius z → radius z ≤ 4*R → charge i j 2 ν z ≤
      B * double i j ν R ^ 2 * (((4*R:ℕ):ℝ)/radius z)^(2+2*η))
    (hx : x ∈ front₀ p 0 R R) (hy : y ∈ front₀ p 0 R R) (hd : 1 ≤ d) (hz : d ≤ radius (y-x)) :
    covariance i j ν R x y ≤ B * 4^(2+2*η) * gain R η d / (d:ℝ)^3 := by
  have hr : (0:ℝ) < R := Nat.cast_pos.mpr hR
  have ht := Growth.profile h.state h.ne
  have hu := ht.double_pos R
  have hn : (3:ℝ) ≤ N := by exact_mod_cast h.lower
  have hq : ((N:ℝ)-2) / (2*N) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  rw [covariance, Source.link_amp h.state h.ne, ← cov_power hR hd]
  refine div_le_of_le_mul₀ (unit_pos h hR).le (by positivity) ?_
  refine (mul_le_of_le_one_left (ht.double_charge_nonneg _) hq).trans
    ((hp _ (hd.trans hz) (radius_le.mpr (diff_box hx hy))).trans ?_)
  have hs := Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left
    (Nat.cast_nonneg (α := ℝ) (4*R)) (Nat.cast_pos.mpr hd) (Nat.cast_le.mpr hz))
      (by positivity : 0 ≤ 2+2*η)
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq ?_
  unfold unit
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
