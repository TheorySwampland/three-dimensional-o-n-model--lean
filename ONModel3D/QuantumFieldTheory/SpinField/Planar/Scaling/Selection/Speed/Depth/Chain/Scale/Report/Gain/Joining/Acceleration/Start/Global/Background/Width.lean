module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Background.Table
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Trade a fixed amount of width for one insertion. Only the excess over the recorded cloud is damped. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Background

open Network Network.Flow MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Real (exp)
open scoped Classical Topology

variable {κ I Z α : Type} [Fintype α] {F : Frame κ} {M : Model F} {m n k h₀ : ℕ}
    {η θ : Wide} {B : ℝ}
    (q : α → Atlas.Space) (d : α → ℝ)

local notation "W" => Surface.State I Z M m

def mass (x : W) := extent q d (1/(m:ℝ)) x.2.val F

theorem measurable_mass :
    Measurable (mass (M := M) (m := m) (I := I) (Z := Z) q d) :=
  (measurable_extent q d (1/(m:ℝ))).comp (measurable_subtypeVal.comp measurable_snd)

theorem mass_nonneg (hd : ∀ i, 0 < d i) (x : W) : 0 ≤ mass q d x :=
  extent_nonneg q d _ _ hd

def debit (_h : η.val < θ.val) (n : ℕ) (x : W) :=
  exp (-((θ.val-η.val)/n)*mass q d x)

theorem measurable_debit (h : η.val < θ.val) (n : ℕ) :
    Measurable (debit (M := M) (m := m) (I := I) (Z := Z) q d h n) :=
  ((measurable_mass q d).const_mul _).exp

theorem debit_le (hd : ∀ i, 0 < d i) (h : η.val < θ.val) (n : ℕ) (x : W) :
    |debit q d h n x| ≤ 1 := by
  rw [debit,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (div_nonneg (sub_nonneg.mpr h.le) (Nat.cast_nonneg _)))
    (mass_nonneg q d hd x)

omit [Fintype α] in
theorem debit_price (h : η.val < θ.val) (hk : k < n) (x : W) :
    price M q d (1/(m:ℝ)) (Start.width h n k) x.2.val * debit q d h n x =
      price M q d (1/(m:ℝ)) (Start.width h n (k+1)) x.2.val := by
  rw [debit,price,price,Start.width_step h hk,mass,mul_assoc _ (exp _),← Real.exp_add,
    neg_mul,← sub_eq_add_neg,← sub_mul]

omit [Fintype α] in
theorem debit_mass (h : η.val < θ.val) (hn : 0 < n) (x : W) :
    debit q d h n x * mass q d x ≤ n * (θ.val-η.val)⁻¹ := by
  have hd := sub_pos.mpr h
  have hp := div_pos hd (Nat.cast_pos.mpr hn : (0:ℝ) < n)
  apply le_of_mul_le_mul_left _ hp
  rw [debit,neg_mul,Real.exp_neg]
  calc
    _ = (((θ.val-η.val)/n)*mass q d x) / exp (((θ.val-η.val)/n)*mass q d x) := by ring
    _ ≤ 1 := (div_le_iff₀ (Real.exp_pos _)).mpr (by
      rw [one_mul]
      exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    _ = _ := by field_simp

theorem debit_bound (hd : ∀ i, 0 < d i) (hB : 1 ≤ B) (h : η.val < θ.val)
    (hn : 0 < n) (hh : h₀ ≤ n) (x : W) (i : ℕ) :
    debit q d h n x * ((h₀ + mass q d x) * B^(i+1)) ≤
      n * Start.factor B (θ.val-η.val)^(i+1) := by
  have hδ := sub_pos.mpr h
  have hp : 0 < B := one_pos.trans_le hB
  have he : debit q d h n x * (h₀ + mass q d x) ≤ n * (1+(θ.val-η.val)⁻¹) := by
    rw [mul_add,mul_add,mul_one]
    exact add_le_add ((mul_le_of_le_one_left (Nat.cast_nonneg h₀)
      ((le_abs_self _).trans (debit_le q d hd h n x))).trans (Nat.cast_le.mpr hh))
      (debit_mass q d h hn x)
  rw [← mul_assoc,Start.factor,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (he.trans (mul_le_mul_of_nonneg_left (le_self_pow₀
      (le_add_of_nonneg_right (by positivity)) (by omega)) (Nat.cast_nonneg _))) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Background
end
