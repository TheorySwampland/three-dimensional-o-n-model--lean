module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Leg.Weight
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Ground.Nested
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Transfer

/-! Single-spin prediction with any prescribed integral moment and
any fixed number of spatial differences. The initial radius is fixed
after choosing both orders. The axial estimate pays for the initial
differences and for the mirrors at all larger radii. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Leg

open Filter PhaseDiagram QuantumFieldTheory.SpinField
open Planar.Scaling.Thermal
open Planar.Stress.Fixed (Observable)
open Planar.Stress.Fixed.Shell (mirror)
open Planar.Stress.Fixed.Construction.Displacement (differences)
open Heated.Rigid.Truncate (high high_nonneg)
open Pairing (unit)
open NonGaussian (betaChi)

variable {β : ℝ}
local notation "ν" => XY.freeState β

theorem supported (k : Fin 2) (s : ℕ) :
    DependsOn (fun σ : SpinConfiguration 2 => (σ 0).val k) (box s : Set Site) :=
  fun _ _ e => congrArg (fun x : Spin 2 => x.val k) (e 0 (Critical.mem_box_norm.mpr (by simp)))

private theorem plain (k : Fin 2) (I : List (Fin 3)) (σ : SpinConfiguration 2) :
    |differences I (fun τ => (τ 0).val k) σ| ≤ (2:ℝ)^I.length := by
  induction I generalizing σ with
  | nil =>
    rw [differences,List.length_nil,pow_zero]
    exact Critical.Activation.abs_coord_le (N := 2) k _
  | cons i I ih =>
    rw [differences,List.length_cons,pow_succ',two_mul]
    exact (abs_sub ..).trans (add_le_add (ih _) (ih _))

private theorem start (k : Fin 2) {s P M : ℕ} (hs : 1 ≤ s) (hP : 0 < P)
    (I : List (Fin 3)) (hI : I.length ≤ M) :
    (s:ℝ)^((1:ℝ)+I.length) * high β P (differences I (fun σ => (σ 0).val k)) s ≤
      (s:ℝ)^((1:ℝ)+M) * 2^M := by
  refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hs)
    (by gcongr)) (Heated.Rigid.Ground.high_plain _ _ hP (by positivity) ?_)
    (high_nonneg ..) (by positivity)
  exact fun σ => (plain k I σ).trans (pow_le_pow_right₀ (by norm_num) hI)

theorem point_at (hν : Detect.Row β ν) (ha : Determinant.AxialPower β)
    (p m : ℕ) (hp : 0 < p) :
    ∃ C > (0:ℝ), ∀ᶠ r : ℕ in atTop, ∀ k : Fin 2, ∀ I : List (Fin 3), I.length ≤ m →
      high β p (differences I (fun σ => (σ 0).val k)) r ≤ C * unit ν r / (r:ℝ)^I.length := by
  obtain ⟨M,s₀,C,hC,ht⟩ := Transfer.transport (128+2*p) p m (by omega) hp (by omega)
    (by norm_num : (0:ℝ) ≤ 1) (by norm_num)
  obtain ⟨D,hD,hd⟩ := growth hν ha
  let s := max 1 s₀
  have hs : 1 ≤ s := le_max_left ..
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  let B := (s:ℝ)^((1:ℝ)+M) * 2^M
  have hu := mul_pos hs' (positive hν s)
  let v := max 1 (B / (s * unit ν s))
  have hv : 1 ≤ v := le_max_left ..
  have hv' : 0 < v := zero_lt_one.trans_le hv
  refine ⟨C*(v*D),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*s)] with r hr k I hI
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr (by omega)
  have hw := mul_pos hr' (positive hν r)
  let A := v*D*((r:ℝ)*unit ν r)
  have hA : 0 < A := mul_pos (mul_pos hv' hD) hw
  have hb : B ≤ A := by
    refine ((div_le_iff₀ hu).mp (show B / (s * unit ν s) ≤ v from le_max_right ..)).trans ?_
    rw [show A = v * (D * ((r:ℝ) * unit ν r)) from mul_assoc ..]
    exact mul_le_mul_of_nonneg_left (hd s r hs (by omega)) hv'.le
  have hm (n : ℕ) (hn : 2*s ≤ n) (hle : n ≤ r) :
      (n:ℝ)^(1:ℝ) * mirror ν (fun σ => (σ 0).val k) n ≤ A := by
    rw [Real.rpow_one]
    refine (mul_le_mul_of_nonneg_left (mirror_le hν n k) (Nat.cast_nonneg _)).trans
      ((hd n r (by omega) hle).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hD.le hv) hw.le
  have h := ht hν (le_max_right 1 s₀) hs hr hA.le (by fun_prop) (supported k _)
    (fun J hJ => (start k hs (by omega : 0 < 128+2*p) J hJ).trans hb) hm I hI
  rw [Real.rpow_add hr',Real.rpow_one,Real.rpow_natCast] at h
  rw [le_div_iff₀ (pow_pos hr' _)]
  apply le_of_mul_le_mul_left _ hr'
  rw [mul_comm (high ..),← mul_assoc]
  exact h.trans_eq (by unfold A; ring)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Leg
