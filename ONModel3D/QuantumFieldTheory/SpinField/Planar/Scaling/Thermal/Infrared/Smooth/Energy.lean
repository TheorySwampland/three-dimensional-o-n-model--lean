module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Smooth.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Smooth.Reading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Energy
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Sliding
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tested

/-! Uniform variance cost for the finite magnetic board. The input
may vary along the sequence while both comparison factors stay fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Smooth

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Planar.Recovery (location)
open Planar.Recovery.Smooth (board board_card potential cost)
open Planar.Recovery.Block.Smooth

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {a : Spacing}
    {U W : Set (Point 2)} {K : ℕ} {C ε r A : ℝ}

theorem amplitude (hν : Mesh.Input ν) (k : ℕ) (a : Spacing) :
    Critical.amplitude ν (meshRadius a) ≤
      factor k * Critical.amplitude ν (meshRadius (fine k a)) := by
  rw [fine_radius]
  let n := meshRadius a
  let m := scale k
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (meshRadius_pos a)
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (scale_pos k)
  have h := sliding_of_reflection hν.reflected hν.symmetric hν.positive.twoPoint_nonneg (meshRadius_pos a) (Nat.le_mul_of_pos_left n (scale_pos k))
  change boxSum ν (m*n) / (↑(m*n:ℕ):ℝ)^2 ≤ slidingConstant * (boxSum ν n / (n:ℝ)^2) at h
  rw [Nat.cast_mul] at h
  field_simp at h
  have hs : 0 < Real.sqrt ((n:ℝ)^3 * boxSum ν n) :=
    Real.sqrt_pos.mpr (mul_pos (pow_pos hn _) (susceptibility_pos hν.positive.twoPoint_nonneg _))
  change (Real.sqrt ((n:ℝ)^3 * boxSum ν n))⁻¹ ≤
    Real.sqrt (slidingConstant * (m:ℝ)^5) *
      (Real.sqrt ((↑(m*n:ℕ):ℝ)^3 * boxSum ν (m*n)))⁻¹
  have hs' : 0 < Real.sqrt ((↑(m*n:ℕ):ℝ)^3 * boxSum ν (m*n)) :=
    Real.sqrt_pos.mpr (mul_pos (pow_pos (Nat.cast_pos.mpr
    (Nat.mul_pos (scale_pos k) (meshRadius_pos a))) 3) (susceptibility_pos hν.positive.twoPoint_nonneg (m*n)))
  rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ hs hs',one_mul,
    ← Real.sqrt_mul (mul_nonneg slidingConstant_pos.le (by positivity)),Nat.cast_mul]
  apply Real.sqrt_le_sqrt
  linarith only [mul_le_mul_of_nonneg_left h (pow_pos (mul_pos hm hn) 3).le]

private theorem board_row (hν : Mesh.Input ν) (a : Spacing) {x : Site}
    (hx : x ∈ board a) :
    ∑ y ∈ board a, twoPoint ν (y-x) ≤
      144 * slidingConstant * boxSum ν (meshRadius a) := by
  let R := meshRadius a
  have hR : 0 < R := meshRadius_pos a
  have hg : ∀ x, 0 ≤ twoPoint ν x := hν.positive.twoPoint_nonneg
  have hl : R ≤ 2 * (6 * R) := by omega
  have hr := sliding_of_reflection hν.reflected hν.symmetric hν.positive.twoPoint_nonneg hR hl
  change boxSum ν (2*(6*R)) / (↑(2*(6*R):ℕ):ℝ)^2 ≤
    slidingConstant * (boxSum ν R / (R:ℝ)^2) at hr
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat,
    div_le_iff₀ (by positivity)] at hr
  refine (sum_spinTwoPoint_le hg
    (fun y hy => sub_mem_double_box (show y ∈ box (6 * R) from hy) hx)).trans (hr.trans_eq ?_)
  change _ = 144 * slidingConstant * boxSum ν R
  field_simp
  ring

private theorem potential_bound {u : Site → ℝ} {H : ℝ} (hν : Mesh.Input ν)
    (hu : ∀ y, |u y| ≤ H) (x : Site) (hx : x ∈ board a) :
    |potential ν a u x| ≤ H * (144 * slidingConstant * boxSum ν (meshRadius a)) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hH := (abs_nonneg _).trans (hu x)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (board_row hν a hx) hH)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => by
    have hn : 0 ≤ twoPoint ν (y-x) := hν.positive.twoPoint_nonneg _
    rw [abs_mul,abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_right (hu y) hn

theorem energy {ι : Type} [Fintype ι] (T : Cover U W K ι r)
    (hν : Mesh.Input ν) (hC : 0 < C) (hε : 0 < ε) (hε' : ε ≤ 1)
    (ha : a.val ≤ r/4) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ A * Critical.amplitude ν (meshRadius (fine K a)))
    (hr : ∀ x x' : Site, dist (location a x) (location a x') ≤ 4*r →
      ∑ y ∈ board (fine K a), |twoPoint ν (y-x') - twoPoint ν (y-x)| ≤ ε * boxSum ν (meshRadius (fine K a)))
    {V : Finset Site} {w : Site → ℝ} {b : ι → ℝ}
    (hV : (↑V : Set Site) ⊆ location a ⁻¹' U) (hw : ∀ x ∈ V, |w x| ≤ C)
    (hb : ∀ y, |T.expand a (T.coefficient a V w) y - T.expand a b y| ≤ ε) :
    spinForm ν (board (fine K a)) (fun x => t * T.difference a V w b x) ≤ cost A C * ε := by
  let H := 1000001*C+1
  let X := boxSum ν (meshRadius (fine K a))
  have hH : 0 < H := by unfold H; positivity
  have hX : 0 < X := susceptibility_pos hν.positive.twoPoint_nonneg _
  have hK := slidingConstant_pos
  have hd := T.difference_bound ha hC hV hw (fun y => (hb y).trans hε')
  have he := T.dual_bound ha hC (show 0 ≤ H * (ε * X) by positivity) hV hw hε hb
    (potential ν (fine K a) (T.difference a V w b)) (potential_bound hν hd)
    (fun x y hxy => Planar.Recovery.Smooth.potential_change hd x y (hr x y hxy))
  rw [Planar.Recovery.Smooth.form_eq]
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans he) (sq_nonneg _)).trans ?_
  have hc : 0 ≤ C * (H * (ε * X)) + ε * (H * (144 * slidingConstant * X)) :=
    by positivity
  refine (mul_le_mul (pow_le_pow_left₀ ht hu 2)
    (mul_le_mul_of_nonneg_right (board_card (fine K a)) hc)
    (mul_nonneg (Nat.cast_nonneg _) hc) (sq_nonneg _)).trans_eq ?_
  have hbase : Critical.amplitude ν (meshRadius (fine K a)) ^ 2 * ((meshRadius (fine K a):ℝ)^3 * X) = 1 :=
    amplitude_sq_mul hν.positive.twoPoint_nonneg (meshRadius_pos (fine K a))
  calc
    _ = cost A C * ε * (Critical.amplitude ν (meshRadius (fine K a)) ^ 2 *
        ((meshRadius (fine K a):ℝ)^3 * X)) := by
          unfold cost H
          ring
    _ = _ := by rw [hbase,mul_one]

theorem mean_bound (hν : Mesh.Input ν)
    {V : Finset Site} {w : Site → ℝ} {d : ℝ} (hd : 0 < d)
    (hw : spinForm ν V w ≤ d^2) (k : Fin (2 : ℕ+).val) :
    (∫ σ, |weightedSpin V w σ k| ∂ν.toMeasure) ≤ d := by
  have hmem : MemLp (fun σ : SpinConfiguration 2 => |weightedSpin V w σ k|) 2 ν.toMeasure :=
    (continuous_weightedSpin_apply 2 V w k).abs.memLp_of_hasCompactSupport (.of_compactSpace _)
  have he := StatisticalMechanics.Stiffness.Stem.sq_integral_le hmem
  simp only [sq_abs,hν.symmetric.integral_weightedSpin_sq hν.reflected.stationary] at he
  exact le_of_sq_le_sq (he.trans ((div_le_div_of_nonneg_right hw
    (by positivity)).trans (div_le_self (sq_nonneg _) (by norm_num)))) hd.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Smooth
end
