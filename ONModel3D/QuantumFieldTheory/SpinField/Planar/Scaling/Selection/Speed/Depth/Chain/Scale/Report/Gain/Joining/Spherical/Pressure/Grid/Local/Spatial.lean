module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Weight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A local operator on a connected support sees the maximal spatial
weight there at a cost exponential in the support size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local

open Finset Reference Atlas Pressure.Geometry
open Spherical.Projection (Canvas height rate)
open Real (exp)
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A} {ξ₀ τ r B R C : ℝ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

def Valid (ha : 0 ≤ A) (u : Cell n → ℝ) : Prop :=
  ∀ i ∈ active n A ha, ∀ x ∈ i, exp (height u i) ≤ exp 1 ^ i.card * exp (u x)

theorem valid (hn : 0 < n) (ht : 0 ≤ τ) (hr : 0 < r) (h : 1 ≤ r*n)
    (hc : τ*A ≤ 1) (z : Atlas.Space) : Valid ha (rate n τ r z) := by
  intro i hi x hx
  have hh := active_connected i hi
  have hb := growth hh (z := @Cell.center n) (r := A/n) (fun _ _ h => h) hx i.card
  rw [min_eq_left (Nat.le_succ _)] at hb
  have hu := eq_of_subset_of_card_le (filter_subset _ _) hb
  rw [height,dite_eq_left hh.1,← Real.exp_natCast_mul,mul_one,← Real.exp_add,Real.exp_le_exp]
  refine sup'_le _ _ fun y hy => ?_
  have hd := (mem_filter.mp (hu.symm.subset hy : y ∈ near i Cell.center x (A/n) i.card)).2
  have he : dist y.center z ≤ i.card*(A/n) + dist x.center z :=
    (dist_triangle _ x.center _).trans (add_le_add hd le_rfl)
  unfold Spherical.Projection.rate
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he ht) hr.le).trans ?_
  rw [mul_add,add_div]
  refine add_le_add ?_ le_rfl
  rw [mul_left_comm]
  calc
    (i.card:ℝ) * (τ * (A / n)) / r = i.card * (τ*A/(r*n)) := by
      field_simp
    _ ≤ i.card := mul_le_of_le_one_right (Nat.cast_nonneg _)
      ((div_le_iff₀ (by positivity)).mpr (by rw [one_mul]; exact hc.trans h))

def Depends {I : Type} (i : Finset I) (f : (I → U) → W) : Prop :=
  ∀ x y, Set.EqOn x y ↑i → f x = f y

theorem weighted {u : Cell n → ℝ} (hv : Valid ha u)
    {i : Finset (Cell n)} (hi : i ∈ active n A ha)
    (f : (Cell n → U) →L[ℝ] W) (hf : Depends i f) (y : Cell n → U) :
    exp (height u i) * ‖f y‖ ≤ ‖f‖ * (exp 1 ^ i.card * ‖Locality.weight u y‖) := by
  let x := (↑i : Set (Cell n)).indicator y
  have he : f y = f x := hf _ _ fun a ha => (Set.indicator_of_mem ha _).symm
  rw [he,← Real.norm_of_nonneg (Real.exp_pos _).le,← norm_smul,← map_smul]
  refine f.le_opNorm_of_le ((pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_)
  intro a
  rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  by_cases hx : a ∈ i
  · rw [show x a = y a from Set.indicator_of_mem hx _]
    refine (mul_le_mul_of_nonneg_right (hv i hi a hx) (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (norm_le_pi_norm (Locality.weight u y) a))
      (by positivity)
    change _ ≤ ‖exp (u a) • y a‖
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [show x a = 0 from Set.indicator_of_notMem hx _,norm_zero,mul_zero]
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local
end
