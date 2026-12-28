module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Growth
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Envelope
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Point
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The axial bound controls pairs of physical points even when their
lattice cells agree. An inverse square is integrable in dimension three
and suffices for the covariance on all overlapping windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Collision Filter MeasureTheory NonGaussian Threshold QFTInfra.Foundation
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2} {η : ℝ}

private theorem point (hν : IsFreeBoundaryState betaChi ν) :
    ∃ A : ℝ, 0 < A ∧ ∀ z : Site, ∃ k : ℕ, 1 ≤ k ∧ ‖z‖ + 1 ≤ 3 * (k : ℝ) ∧
      twoPoint ν z ≤ A * axial ν k := by
  have h₁ := axial_pos hν 1
  let A := max 1 (axial ν 1)⁻¹
  have ha : 1 ≤ A := le_max_left _ _
  refine ⟨A, one_pos.trans_le ha, fun z => ?_⟩
  let k := ⌊‖z‖⌋₊
  have hf : ‖z‖ < k + (1 : ℝ) := Nat.lt_floor_add_one _
  rcases le_or_gt 1 k with hk | hk
  · refine ⟨k, hk, by linarith [(Nat.one_le_cast.mpr hk : (1 : ℝ) ≤ k)], ?_⟩
    exact (twoPoint_le_axial_of_norm hν (Nat.floor_le (norm_nonneg z))).trans
      (le_mul_of_one_le_left (axial_nonneg hν _) ha)
  · have hz : k = 0 := Nat.lt_one_iff.mp hk
    rw [hz, Nat.cast_zero] at hf
    refine ⟨1, le_rfl, by push_cast; linarith, ?_⟩
    have hu : twoPoint ν z ≤ 1 := (le_abs_self _).trans
      (StatisticalMechanics.PhaseDiagram.abs_spinTwoPoint_le_one ν z)
    exact hu.trans ((inv_mul_cancel₀ h₁.ne').symm.le.trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) h₁.le))

private theorem grid_ratio {k n : ℕ} (hk : 1 ≤ k) (hn : 0 < n) {d : ℝ}
    (hd : 0 < d) (hle : d ≤ (n : ℝ)⁻¹ * (3 * k)) :
    ((n : ℝ) / (min k n : ℕ)) ^ 2 ≤ 9 * (1 + d ^ (-(2 : ℝ))) := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [Real.rpow_neg hd.le, Real.rpow_two]
  rcases le_total k n with h | h
  · rw [min_eq_left h]
    have hx : (n : ℝ) / k ≤ 3 / d := by
      rw [div_le_div_iff₀ hq hd]
      exact (le_inv_mul_iff₀ hp).mp hle
    refine (pow_le_pow_left₀ (by positivity) hx 2).trans ?_
    rw [div_pow, div_eq_mul_inv]
    nlinarith
  · rw [min_eq_right h, div_self hp.ne']
    nlinarith [show 0 ≤ (d ^ 2)⁻¹ by positivity]

theorem Growth.grid (h : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) {n : ℕ → ℕ} (hn : ∀ j, 0 < n j)
    (ht : Tendsto n atTop atTop)
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p)
      (reciprocal (n j) (hn j))) atTop (𝓝 μ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∀ x y : Point 2, x ≠ y →
      |Collision.grid ν (probeUnit ν S p) (reciprocal (n j) (hn j)) x y| ≤
        C * (1 + ‖x - y‖ ^ (-(2 : ℝ))) := by
  obtain ⟨_, D, _, hD, hb⟩ := h.powers
  obtain ⟨A, hA, ha⟩ := point hν
  have hf := tendsto_axial hν hS hp hn ht hl (m := n) one_pos
    (tendsto_const_nhds.congr fun j => (div_self (Nat.cast_pos.mpr (hn j)).ne').symm)
  let B := |2 * line μ 1| + 1
  have hB : 0 < B := by unfold B; positivity
  have hu : 2 * line μ 1 < B := (le_abs_self _).trans_lt (lt_add_one _)
  refine ⟨A * D * 9 * B, by positivity, ?_⟩
  filter_upwards [hf.eventually_le_const hu] with j hj x y hxy
  let a := reciprocal (n j) (hn j)
  let z := cell a x - cell a y
  let u := factor ν S p (n j) (hn j)
  have hu' : 0 ≤ u := sq_nonneg _
  change |u * twoPoint ν z| ≤ _
  rw [abs_of_nonneg (mul_nonneg hu' (twoPoint_nonneg hν _))]
  obtain ⟨k, hk, hk', hz⟩ := ha z
  let r := min k (n j)
  have hr : 1 ≤ r := le_min hk (hn j)
  have hq : r ≤ n j := min_le_right _ _
  have hx := grid_ratio hk (hn j) (norm_sub_pos_iff.mpr hxy)
    ((cell_gap a x y).trans (mul_le_mul_of_nonneg_left hk' a.property.le))
  have ht' : 1 ≤ (n j : ℝ) / r :=
    (one_le_div (Nat.cast_pos.mpr hr)).mpr (Nat.cast_le.mpr hq)
  have hpow := Real.rpow_le_rpow_of_exponent_le ht'
    (show 3 / 2 - η ≤ (2 : ℝ) by linarith [h.gap])
  rw [Real.rpow_two] at hpow
  have hratio := (hb r (n j) hr hq).2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hpow.trans hx) hD.le) (axial_nonneg hν _))
  have hpoint := hz.trans (mul_le_mul_of_nonneg_left
    ((axial_antitone hν (show r ≤ k from min_le_left _ _)).trans hratio) hA.le)
  refine (mul_le_mul_of_nonneg_left hpoint hu').trans ?_
  rw [mul_right_comm _ B]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hj (by positivity))
  unfold u
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
