module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Definition

/-! # The compensated two-point function and its reflection rules -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

namespace Residual

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {A : Action E} {U : Submodule ℝ E} {J : Space → Module.End ℝ E}
    {H : ℝ → Form E} {m : ℕ} {d : ℝ} {a b z : Space} {x y : E}
    (R : Residual A U J H m d)

def F : Space → Form E := remove R.G R.S m d

def C : Space → Module.End ℝ E := mirrorMap R.S J

def K (a z : Space) : Form E := (R.F z).compl₁₂ LinearMap.id (R.C a)

theorem C_apply (a : Space) (x : E) : R.C a x = R.S a (J a x) := rfl

theorem K_apply (a z : Space) (x y : E) : R.K a z x y = R.F z x (R.C a y) := rfl

theorem F_apply (hz : z ≠ 0) (x y : E) :
    R.F z x y = (‖z‖^(2*d) * (-1:ℝ)^m) * R.G z x (R.S z y) :=
  remove_apply hz _ _ _ _ _ _

theorem F_zero (x y : E) : R.F 0 x y = 0 := by simp [F,remove]

theorem C_mem (ha : Normal a) (hx : x ∈ isotype A m d) :
    R.C a x ∈ isotype A m d :=
  R.fluxType _ _ (R.actualType _ ha _ hx)

theorem C_sector (a : Space) (hx : x ∈ sector A U m d) :
    R.C a x ∈ sector A U m d :=
  R.flux _ _ (R.actual _ _ hx)

theorem C_squared (ha : Normal a) (hx : x ∈ isotype A m d) :
    R.C a (R.C a x) = ((-1:ℝ)^m) • x := by
  have hne : a ≠ 0 := norm_ne_zero_iff.mp (ha.unit.trans_ne one_ne_zero)
  rw [R.C_apply,R.C_apply, ← R.fixAxis _ ha _ (R.actualType _ ha x hx),
    R.involution _ ha _ hx, R.square _ hne _ hx]

theorem F_exchange (hx : x ∈ isotype A m d) (hy : y ∈ isotype A m d) (z : Space) :
    R.F (-z) x y = R.F z y x := by
  by_cases hz : z = 0
  · simp [hz,R.F_zero]
  have he := R.simultaneous z hz z hz y hy x hx
  rw [R.square z hz x hx,map_smul,smul_eq_mul] at he
  rw [R.F_apply (neg_ne_zero.mpr hz),R.F_apply hz,norm_neg,R.reverse _ hz _ hy,
    R.exchange _ hz,map_smul,LinearMap.smul_apply,smul_eq_mul,he]

theorem F_mirror (ha : Normal a) (hx : x ∈ isotype A m d) (hy : y ∈ isotype A m d)
    (z : Space) : R.F (-(turn a z)) (R.C a x) (R.C a y) = (-1:ℝ)^m * R.F z x y := by
  by_cases hz : z = 0
  · simp [hz,R.F_zero]
  have hne : a ≠ 0 := norm_ne_zero_iff.mp (ha.unit.trans_ne one_ne_zero)
  have ht : -(turn a z) ≠ 0 := neg_ne_zero.mpr ((turn a).map_ne_zero_iff.mpr hz)
  rw [R.F_apply ht, R.F_apply hz, norm_neg, (turn a).norm_map,
    R.C_apply,R.C_apply,R.fixAxis _ ha _ hx,R.fixAxis _ ha _ hy,
    R.conjugate _ ha _ hz _ (R.fluxType _ _ hy),map_smul,smul_eq_mul,
    R.reflect _ ha _ hz,R.simultaneous _ hne _ hz _ hx _ hy]
  ring

theorem K_swap (ha : Normal a) (hx : x ∈ isotype A m d) (hy : y ∈ isotype A m d)
    (z : Space) : R.K a (turn a z) y x = R.K a z x y := by
  have he := R.F_mirror ha hx (R.C_mem ha hy) z
  rw [R.C_squared ha hy,map_smul,smul_eq_mul,R.F_exchange (R.C_mem ha hx) hy] at he
  exact mul_left_cancel₀ (pow_ne_zero m (by norm_num : (-1:ℝ) ≠ 0)) he

theorem K_axis (ha : Normal a) {t : ℝ} (ht : 0 < t) (x : E) (hy : y ∈ isotype A m d) :
    R.K a (t • a) x y = t^(2*d) * R.G (t • a) x (J a y) := by
  have hne : a ≠ 0 := norm_ne_zero_iff.mp (ha.unit.trans_ne one_ne_zero)
  have hε : (-1:ℝ)^m * (-1)^m = 1 := by rw [← mul_pow]; simp
  rw [R.K_apply, R.F_apply (smul_ne_zero ht.ne' hne), norm_smul, Real.norm_eq_abs,
    abs_of_pos ht, ha.unit, mul_one, R.ray _ ha _ ht _ (R.C_mem ha hy),R.C_apply,
    R.square _ hne _ (R.actualType _ ha _ hy),map_smul,smul_eq_mul]
  calc
    _ = t^(2*d) * ((-1:ℝ)^m * (-1)^m) * R.G (t • a) x (J a y) := by ring
    _ = _ := by rw [hε,mul_one]

theorem K_unit (ha : Normal a) (hx : x ∈ isotype A m d) : 0 ≤ R.K a a x x := by
  have he := R.K_axis ha one_pos x hx
  rw [one_smul, Real.one_rpow, one_mul] at he
  exact he.symm ▸ R.squareAtOne _ ha _ hx

theorem K_coord (i : Fin 3) {t : ℝ} (ht : 0 < t) (hx : x ∈ sector A U m d) :
    R.K (basis i) (t • basis i) x x = t^(2*d) * H t (R.orient i x) (R.orient i x) := by
  rw [R.K_axis (.coord i) ht _ hx.2, R.axis i t ht _ hx]

end Residual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
