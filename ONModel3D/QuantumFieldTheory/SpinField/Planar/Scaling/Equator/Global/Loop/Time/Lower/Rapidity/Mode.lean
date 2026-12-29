module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Sharp.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Rapidity.Decay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Axial charts for a fixed pair of readings with a retained transverse frequency. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Sharp.Rapidity

open Set Filter MeasureTheory
open Stress.Fixed.Construction.Mesh.Rotation

variable {R s : ℝ} {K H : Type*} [TopologicalSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def gate (k : ℝ) : C(ℝ,ℂ) :=
  ⟨fun x => ((min 1 (max 0 (Real.arccos x - k)) : ℝ) : ℂ),by fun_prop⟩

theorem gate_bound (k x : ℝ) : ‖gate k x‖ ≤ 1 := by
  change ‖((min 1 (max 0 (Real.arccos x - k)) : ℝ) : ℂ)‖ ≤ 1
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
  exact min_le_left _ _

theorem gate_unit (k : ℝ) {x : ℂ} (hx : ‖x‖ = 1) :
    gate k x.re = ((min 1 (max 0 (|x.arg| - k)) : ℝ) : ℂ) := by
  have he := Complex.norm_mul_cos_arg x
  rw [hx,one_mul] at he
  have ha := Real.arccos_eq_of_eq_cos (abs_nonneg x.arg) (Complex.abs_arg_le_pi x)
    (he.symm.trans (Real.cos_abs x.arg).symm)
  simp only [gate,ContinuousMap.coe_mk,ha]

variable (D : Cone.Modes K 3 R)

/-- The filter is positive precisely above the given absolute momentum. -/
def screen (k : ℝ) : C(K,ℝ) :=
  ⟨fun u => min 1 (max 0 (|D.py u| - k)),by fun_prop⟩

theorem screen_bound (k : ℝ) (u : K) : screen D k u ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem screen_pos (k : ℝ) (u : K) : 0 < screen D k u ↔ k < |D.py u| := by
  simp [screen,lt_min_iff,lt_max_iff,sub_pos]

def symbol (m N : ℕ) (z w : ℂ) : C(K,ℂ) :=
  D.symbol 0 (((N:ℂ)*z-m)/R) (((N:ℂ)*w)/R) 0

theorem symbol_apply (hR : 1 ≤ R) (m N : ℕ) (z w : ℂ) (u : K) :
    symbol D m N z w u = Complex.exp
      (-(((N:ℂ)*z-m)*D.energy u) + Complex.I*((N:ℂ)*w*D.px u)) := by
  have hr := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hR).ne'
  simp only [symbol,Cone.Modes.symbol,ContinuousMap.coe_mk,Cone.multiplier,Cone.time,
    Cone.space,Complex.cos_zero,Complex.sin_zero,mul_one,mul_zero,zero_mul,add_zero,sub_zero]
  congr 1
  field_simp

theorem symbol_norm (hR : 1 ≤ R) (m N : ℕ) (z w : ℂ) (u : K) :
    ‖symbol D m N z w u‖ = Real.exp
      ((m:ℝ)*D.energy u - (N:ℝ)*(z.re*D.energy u + w.im*D.px u)) := by
  rw [symbol_apply D hR,Complex.norm_exp]
  congr 1
  simp only [Complex.add_re,Complex.neg_re,Complex.mul_re,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,Complex.natCast_im,
    Complex.I_re,Complex.I_im,Complex.mul_im]
  ring

theorem component (hs : 1 + 3*R^(-(1/2:ℝ)) ≤ s) (u : K) :
    |D.px u| ≤ s*D.energy u ∧ |D.py u| ≤ s*D.energy u := by
  have hb := mul_le_mul_of_nonneg_right hs (D.lowP u).1
  exact ⟨(D.lowP u).2.2.trans hb,(D.lowQ u).2.2.trans hb⟩

theorem price (hs : 1 + 3*R^(-(1/2:ℝ)) ≤ s) (z w : ℂ) (u : K) :
    (z.re - s*|w.im|)*D.energy u ≤ z.re*D.energy u + w.im*D.px u := by
  have h : |w.im * D.px u| ≤ |w.im| *(s*D.energy u) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (component D hs u).1 (abs_nonneg _)
  linarith only [neg_le_of_abs_le h]

variable [CompactSpace K] (π : Cone.Rep K H)

theorem symbol_bound (hR : 1 ≤ R) (hs : 1 + 3*R^(-(1/2:ℝ)) ≤ s)
    (m N : ℕ) {z w : ℂ} (h : s*|w.im| ≤ z.re) : ‖symbol D m N z w‖ ≤ Real.exp m := by
  refine (ContinuousMap.norm_le _ (Real.exp_pos _).le).mpr fun u => ?_
  rw [symbol_norm D hR,Real.exp_le_exp]
  obtain ⟨hE,he,_⟩ := D.lowP u
  have hh : D.energy u ≤ 1 := he.trans (Real.rpow_le_one_of_one_le_of_nonpos hR (by norm_num))
  have hc := (mul_nonneg (sub_nonneg.mpr h) hE).trans (price D hs z w u)
  exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hc)).trans
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hh)

/-- The first argument is Euclidean time, the second an axial displacement. -/
def entry (x y : H) (m N : ℕ) (z w : ℂ) : ℂ := inner ℂ x (π (symbol D m N z w) y)

theorem entry_entire (x y : H) (m N : ℕ) {z w : ℂ → ℂ}
    (hz : Differentiable ℂ z) (hw : Differentiable ℂ w) :
    Differentiable ℂ (fun a => entry D π x y m N (z a) (w a)) := by
  have hd : Differentiable ℂ (fun a => π (symbol D m N (z a) (w a))) :=
    fun a => D.differentiableAt_transfer π (differentiableAt_const _)
      ((((differentiableAt_const _).mul (hz a)).sub_const _).div_const _)
      (((differentiableAt_const _).mul (hw a)).div_const _) (differentiableAt_const _)
  exact (innerSL ℂ x).differentiable.comp
    ((ContinuousLinearMap.apply ℂ H y).differentiable.comp hd)

omit [CompleteSpace H] in
theorem operator_bound (x y : H) {T : H →L[ℂ] H} {B : ℝ} (hT : ‖T‖ ≤ B) :
    ‖inner ℂ x (T y)‖ ≤ ‖x‖ * ‖y‖ * B := by
  rw [mul_assoc,mul_comm ‖y‖]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (T.le_of_opNorm_le hT _) (norm_nonneg _))

theorem entry_bound (hR : 1 ≤ R) (hs : 1 + 3*R^(-(1/2:ℝ)) ≤ s)
    (x y : H) (m N : ℕ) {z w : ℂ} (h : s*|w.im| ≤ z.re) :
    ‖entry D π x y m N z w‖ ≤ ‖x‖ * ‖y‖ * Real.exp m :=
  operator_bound _ _ ((NonUnitalStarAlgHom.norm_apply_le _ _).trans
    (symbol_bound D hR hs m N h))

end Sharp.Rapidity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
