module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Gap.Power
import Mathlib.Tactic.Ring

/-! Removing the extra endpoint gaps in the two time orders costs one
power difference on each side. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Gap

open scoped ComplexInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def coefficient (A L T : H →L[ℂ] H) (l r k : ℕ) (x y : H) : ℂ :=
  ⟪(A^l) x,L ((A^r) (T ((A^k) y)))⟫

private theorem contract {M : H →L[ℂ] H} (h : ‖M‖ ≤ 1) (x : H) : ‖M x‖ ≤ ‖x‖ := by
  simpa only [one_mul] using M.le_of_opNorm_le h x

private theorem pow_contract {A : H →L[ℂ] H} (hA : ‖A‖ ≤ 1) (k : ℕ) : ‖A^k‖ ≤ 1 := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    rw [pow_succ]
    change ‖(A^k).comp A‖ ≤ 1
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hA)).trans ih

private theorem right_error {A L T : H →L[ℂ] H} (hn : ‖A‖ ≤ 1) (hL : ‖L‖ ≤ 1) (hT : ‖T‖ ≤ 1)
    {l r n : ℕ} {x y : H} {C D E : ℝ} (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ D)
    (hE : ‖A^(l+n)-A^l‖ ≤ E) :
    ‖coefficient A L T l r (l+n) x y - coefficient A L T l r l x y‖ ≤ C*D*E := by
  let v := (A^(l+n)-A^l) y
  have hE₀ : 0 ≤ E := (norm_nonneg _).trans hE
  have hv : ‖v‖ ≤ E*D := ((A^(l+n)-A^l).le_of_opNorm_le hE y).trans
    (mul_le_mul_of_nonneg_left hy hE₀)
  have hw : ‖L ((A^r) (T v))‖ ≤ E*D := (contract hL _).trans
    ((contract (pow_contract hn r) _).trans ((contract hT _).trans hv))
  have hu : ‖(A^l) x‖ ≤ C := (contract (pow_contract hn l) _).trans hx
  unfold coefficient
  rw [← inner_sub_right,← map_sub,← map_sub,← map_sub,← sub_apply]
  calc
    _ ≤ ‖(A^l) x‖ * ‖L ((A^r) (T v))‖ := norm_inner_le_norm _ _
    _ ≤ C*(E*D) := mul_le_mul hu hw (norm_nonneg _) ((norm_nonneg _).trans hx)
    _ = _ := by ring

private theorem left_error {A L T : H →L[ℂ] H} (hn : ‖A‖ ≤ 1) (hL : ‖L‖ ≤ 1) (hT : ‖T‖ ≤ 1)
    {l r n : ℕ} {x y : H} {C D E : ℝ} (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ D)
    (hE : ‖A^(l+n)-A^l‖ ≤ E) :
    ‖coefficient A L T (l+n) r l x y - coefficient A L T l r l x y‖ ≤ C*D*E := by
  let u := (A^(l+n)-A^l) x
  have hE₀ : 0 ≤ E := (norm_nonneg _).trans hE
  have hu : ‖u‖ ≤ E*C := ((A^(l+n)-A^l).le_of_opNorm_le hE x).trans
    (mul_le_mul_of_nonneg_left hx hE₀)
  have hv : ‖L ((A^r) (T ((A^l) y)))‖ ≤ D := (contract hL _).trans
    ((contract (pow_contract hn r) _).trans ((contract hT _).trans ((contract (pow_contract hn l) _).trans hy)))
  unfold coefficient
  rw [← inner_sub_left,← sub_apply]
  calc
    _ ≤ ‖u‖ * ‖L ((A^r) (T ((A^l) y)))‖ := norm_inner_le_norm _ _
    _ ≤ (E*C)*D := mul_le_mul hu hv (norm_nonneg _) (mul_nonneg hE₀ ((norm_nonneg _).trans hx))
    _ = _ := by ring

theorem compare [CompleteSpace H] {A L T : H →L[ℂ] H}
    (hA : A.IsPositive) (hn : ‖A‖ ≤ 1) (hL : ‖L‖ ≤ 1) (hT : ‖T‖ ≤ 1)
    {l r w : ℕ} (hl : 0 < l) {x y : H} {C D R : ℝ} (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ D)
    (h : ‖coefficient A L T l r (l+r+w) x y - coefficient A T L (l+r+w) r l x y‖ ≤ R) :
    ‖coefficient A L T l r l x y - coefficient A T L l r l x y‖ ≤ R+2*C*D*((r+w:ℕ):ℝ)/l := by
  let P := coefficient A L T l r l x y
  let Q := coefficient A T L l r l x y
  let P' := coefficient A L T l r (l+(r+w)) x y
  let Q' := coefficient A T L (l+(r+w)) r l x y
  have he := power hA hn hl (r+w)
  have hp : ‖P-P'‖ ≤ C*D*(((r+w:ℕ):ℝ)/l) := by
    rw [norm_sub_rev]
    exact right_error hn hL hT hx hy he
  have hq : ‖Q'-Q‖ ≤ C*D*(((r+w:ℕ):ℝ)/l) := left_error hn hT hL hx hy he
  have hh : ‖P'-Q'‖ ≤ R := by simpa only [P',Q',← Nat.add_assoc] using h
  change ‖P-Q‖ ≤ _
  rw [show P-Q = ((P-P')+(P'-Q'))+(Q'-Q) by ring]
  calc
    _ ≤ (‖P-P'‖+‖P'-Q'‖)+‖Q'-Q‖ := (norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (C*D*(((r+w:ℕ):ℝ)/l)+R)+C*D*(((r+w:ℕ):ℝ)/l) := add_le_add (add_le_add hp hh) hq
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Gap
end
