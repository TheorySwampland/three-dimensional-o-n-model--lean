module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Initial.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Merge.Thickness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At the polynomial cutoff either the original observable fits directly or both reports can use disjoint annuli with bounded scale ratios. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Initial

open Critical Finset Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Relay.Layout (Placed)
open Merge (small)
open scoped Classical

variable {m N j c P : ℕ} {z v : Site}

theorem close_scale (hj : 1 ≤ j) (hp : 2 ≤ P) (hv : ‖v‖ ≤ (j:ℝ)^P) :
    small P j v = 64*j^P ∧ max ‖v‖ 1 ≤ (j:ℝ)^P ∧
      ‖v‖ + (j:ℝ)^2 ≤ (small P j v:ℝ)/8 := by
  have hj' : (1:ℝ) ≤ j := Nat.one_le_cast.mpr hj
  have he : small P j v = 64*j^P := by
    rw [small,max_eq_right (Nat.ceil_le.mpr (by rw [Nat.cast_pow]; exact hv : ‖v‖ ≤ (j^P:ℕ)))]
  refine ⟨he,max_le hv (one_le_pow₀ hj'),?_⟩
  rw [he,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  linarith only [hv,pow_le_pow_right₀ hj' hp,norm_nonneg v]

set_option maxHeartbeats 1100000 in
theorem distant_scale (hj : 8 ≤ j) (hp : 4*N+10 ≤ P)
    (ht : width m * (32*Survey.thickness 4 ((c*j)^N)) ≤ j^(P-1))
    (h : Placed m N (c*j) (small P j v) z) (hv : (j:ℝ)^P ≤ ‖v‖) :
    ∃ D : ℕ, j^(4*N+8) ≤ D ∧ D ≤ small P j v ∧ small P j v ≤ 1024*D ∧
      max ‖v‖ 1 ≤ 8*(D:ℝ) ∧ Separation m N (c*j) D (small P j v) z v := by
  have hj' : (8:ℝ) ≤ j := by exact_mod_cast hj
  have hj₀ : (1:ℝ) ≤ j := Nat.one_le_cast.mpr (by omega)
  have h₁ : (1:ℝ) ≤ ‖v‖ := (one_le_pow₀ hj₀).trans hv
  let D := ⌊‖v‖/4⌋₊
  have hD : j^(P-1) ≤ D := by
    apply Nat.le_floor
    rw [Nat.cast_pow,le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
    refine (mul_le_mul_of_nonneg_left (by linarith only [hj'] : (4:ℝ) ≤ j)
      (by positivity : (0:ℝ) ≤ (j:ℝ)^(P-1))).trans ?_
    rwa [← pow_succ,show P-1+1 = P by omega]
  have hd : (1:ℝ) ≤ D := Nat.one_le_cast.mpr ((one_le_pow₀ (by omega : 1 ≤ j)).trans hD)
  have hl : 64*‖v‖ ≤ (small P j v:ℝ) := by
    rw [small,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_max]
    exact mul_le_mul_of_nonneg_left ((Nat.le_ceil _).trans (le_max_left ..)) (by norm_num)
  have hr : (small P j v:ℝ) ≤ 128*‖v‖ := by
    rw [small,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_max,Nat.cast_pow]
    have ha : (⌈‖v‖⌉₊:ℝ) ≤ 2*‖v‖ := by
      linarith only [h₁,Nat.ceil_lt_add_one (norm_nonneg v)]
    refine (mul_le_mul_of_nonneg_left (max_le ha (by linarith only [hv,h₁]))
      (by norm_num : (0:ℝ) ≤ 64)).trans ?_
    linarith only
  have h₂ : 4*(D:ℝ) ≤ ‖v‖ := by
    have hh : (D:ℝ) ≤ ‖v‖/4 := Nat.floor_le (by positivity)
    linarith only [hh]
  have h₃ : ‖v‖ ≤ 8*(D:ℝ) := by
    have hh : ‖v‖/4 < (D:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hh,hd]
  refine ⟨D,(Nat.pow_le_pow_right (by omega : 1 ≤ j) (by omega : 4*N+8 ≤ P-1)).trans hD,?_,?_,
    max_le h₃ (by linarith only [hd]),separation h (ht.trans hD) h₂ hl⟩
  · exact Nat.cast_le (α := ℝ) |>.mp (by linarith only [hl,h₂,h₁])
  exact Nat.cast_le (α := ℝ) |>.mp (by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hr,h₃])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Initial
end
