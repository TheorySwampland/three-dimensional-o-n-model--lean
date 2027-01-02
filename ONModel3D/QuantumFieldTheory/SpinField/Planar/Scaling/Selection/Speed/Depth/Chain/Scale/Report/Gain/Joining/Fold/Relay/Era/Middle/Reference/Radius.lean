module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Radius
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A common small radius pays for every positive coefficient only once in a product, even when the number of unit changes grows with the window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference

open Finset WordJet PowerSeries
open Cut.Program (shrink contract)
open scoped Classical

variable {k d : ℕ} {r G R δ : ℝ} {X Y : Direction}

theorem full (hR : 1 ≤ R) (X : Direction) (k : ℕ) :
    testNorm k 1 X ≤ R^k * testNorm k R⁻¹ X := by
  have hp := zero_lt_one.trans_le hR
  simp only [testNorm,radius_eq,abs_one,one_pow,mul_one,abs_of_pos (inv_pos.mpr hp),mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_left_comm,inv_pow,← div_eq_mul_inv]
  exact le_mul_of_one_le_right (apply_nonneg ..) ((one_le_div (pow_pos hp i)).mpr
    (pow_le_pow_right₀ hR (mem_range_succ_iff.mp hi)))

def Paid (k : ℕ) (r G δ : ℝ) (X Y : Direction) : Prop :=
  testNorm k r X ≤ G ∧ testNorm k r Y ≤ G ∧ testNorm k r (X-Y) ≤ δ

theorem shrink_change (hR : 1 ≤ R) (hG : 1 ≤ G)
    (hx : |coeff 0 X| ≤ G) (hu : testNorm k 1 X ≤ R)
    (he : testNorm k 1 (X-Y) ≤ δ) (hδ : δ ≤ 1) :
    testNorm k 1 Y ≤ 2*R ∧ Paid k R⁻¹ (2*(G+1)) δ X Y := by
  have hY : testNorm k 1 Y ≤ 2*R := by
    have hv := (map_add_le_add (testNorm k 1) X (Y-X)).trans
      (add_le_add hu (show testNorm k 1 (Y-X) ≤ δ from by
        rw [← neg_sub,map_neg_eq_map]; exact he))
    rw [add_comm X (Y-X),sub_add_cancel] at hv
    linarith only [hv,hδ,hR]
  have h₀ : |coeff 0 Y| ≤ G+1 := by
    have h := (test_constant k 1 (X-Y)).trans (he.trans hδ)
    rw [map_sub] at h
    have h' := (abs_sub_abs_le_abs_sub (coeff 0 Y) (coeff 0 X)).trans ((abs_sub_comm ..).trans_le h)
    linarith only [h',hx]
  refine ⟨hY,shrink hR (hx.trans (le_add_of_nonneg_right zero_le_one)) ?_,
    shrink hR h₀ (hY.trans ?_),(contract _ hR).trans he⟩
  · exact hu.trans (le_mul_of_one_le_right (zero_le_one.trans hR)
      (le_add_of_nonneg_left (zero_le_one.trans hG)))
  rw [mul_comm R]
  exact mul_le_mul_of_nonneg_right (by linarith only [hG]) (zero_le_one.trans hR)

theorem accumulate (hG : 1 ≤ G) (hδ : 0 ≤ δ) (f g : ℕ → Direction)
    (h : ∀ i < d, Paid k r G δ (f i) (g i)) :
    Paid k r (G^d) (d*δ*G^d) (∏ i ∈ range d, f i) (∏ i ∈ range d, g i) := by
  have hG' := zero_le_one.trans hG
  induction d with
  | zero =>
    simp only [Paid,prod_range_zero,sub_self,map_zero,test_one,pow_zero,Nat.cast_zero,
      zero_mul,le_refl,and_self]
  | succ d ih =>
    obtain ⟨hf,hg,hd⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    obtain ⟨hf',hg',hd'⟩ := h d (Nat.lt_succ_self d)
    rw [prod_range_succ,prod_range_succ,pow_succ]
    refine ⟨(map_mul_le_mul ..).trans (mul_le_mul hf hf' (apply_nonneg ..) (pow_nonneg hG' _)),
      (map_mul_le_mul ..).trans (mul_le_mul hg hg' (apply_nonneg ..) (pow_nonneg hG' _)),?_⟩
    let P := ∏ i ∈ range d, f i
    let Q := ∏ i ∈ range d, g i
    rw [show P*f d-Q*g d = (P-Q)*f d + Q*(f d-g d) by ring]
    refine (map_add_le_add ..).trans ((add_le_add
      ((map_mul_le_mul ..).trans (mul_le_mul hd hf' (apply_nonneg ..) (by positivity)))
      ((map_mul_le_mul ..).trans (mul_le_mul hg hd' (apply_nonneg ..) (pow_nonneg hG' _)))).trans ?_)
    rw [Nat.cast_add_one]
    exact (add_le_add le_rfl (le_mul_of_one_le_right
      (mul_nonneg (pow_nonneg hG' d) hδ) hG)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference
end
