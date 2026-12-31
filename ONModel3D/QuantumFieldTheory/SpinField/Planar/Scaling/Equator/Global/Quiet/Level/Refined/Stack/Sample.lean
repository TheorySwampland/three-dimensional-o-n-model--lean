module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Steady
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Sampling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The transverse coordinate of each marker varies at the scale of its distance from the endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

open Set Metric Real
open Bow.Fan (Chart Rim Wide Sweep)
open Latitude (widths belt)
open scoped ComplexConjugate

variable {g : Chart} {r b β θ : ℝ}
    {C u φ h t : ℝ} {X Y : ℝ → Set ℂ}

open Bow.Fan (Steady)
open scoped RealInnerProductSpace


theorem normal_steady (s : Sweep C h X Y g) (w : Wide θ g) :
    Steady (50*C) (normal g) := by
  intro r hr t ht
  rw [normal_eq,normal_eq,dist_eq_norm,← mul_sub,norm_mul,Complex.norm_I,one_mul,← dist_eq_norm]
  exact ray_steady s w r hr t ht

theorem axis_steady (s : Sweep C h X Y g) (w : Wide θ g) (hb : |b| ≤ 1) :
    Steady (51*C) (fun r => axis g r b) := by
  intro r hr t ht
  dsimp only
  rw [axis,axis,dist_eq_norm,add_sub_add_comm,← smul_sub]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,Real.norm_eq_abs,← dist_eq_norm,← dist_eq_norm]
  linarith only [s.center r hr t ht,normal_steady s w r hr t ht,
    mul_le_of_le_one_left (dist_nonneg (x := normal g r) (y := normal g t)) hb]

theorem rotate_steady (s : Sweep C h X Y g) (w : Wide θ g) (φ : ℝ) :
    Steady (100*C) (fun r => rotate g r φ) := by
  intro r hr t ht
  dsimp only
  rw [rotate,rotate,dist_eq_norm,add_sub_add_comm,← smul_sub,← smul_sub]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,← dist_eq_norm,← dist_eq_norm]
  linarith only [ray_steady s w r hr t ht,normal_steady s w r hr t ht,
    mul_le_of_le_one_left (dist_nonneg (x := normal g r) (y := normal g t)) (abs_sin_le_one φ),
    mul_le_of_le_one_left (dist_nonneg (x := ray g r) (y := ray g t)) (abs_cos_le_one φ)]

theorem P_steady (s : Sweep C h X Y g) (w : Wide θ g) (hb : |b| ≤ 1) (φ : ℝ) :
    Steady (252*C) (fun r => P g r b φ) := by
  intro r hr t ht
  have hp : 0 < g.radius r := lt_of_lt_of_le (by norm_num) (w.size _ hr).1
  have hq : 0 < g.radius t := lt_of_lt_of_le (by norm_num) (w.size _ ht).1
  dsimp only
  rw [P,P,dist_eq_norm,add_sub_add_comm,show
    size g r b • rotate g r φ - size g t b • rotate g t φ =
    size g r b • (rotate g r φ - rotate g t φ) +
      (size g r b-size g t b) • rotate g t φ by rw [smul_sub,sub_smul]; abel]
  refine (norm_add_le ..).trans ((add_le_add le_rfl (norm_add_le ..)).trans ?_)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (size_pos hp b).le,
    rotate_unit hq (s.rim t ht).start,mul_one,← dist_eq_norm,← dist_eq_norm,← dist_eq_norm]
  linarith only [axis_steady s w hb r hr t ht,rotate_steady s w φ r hr t ht,
    size_steady s w b r hr t ht,
    mul_le_mul_of_nonneg_right (size_small (w.size r hr) hb)
      (dist_nonneg (x := rotate g r φ) (y := rotate g t φ))]

theorem sampling (s : Sweep C h X Y g) (w : Wide θ g) (hC : 1 ≤ C)
    (hb : |b| ≤ 1) (hu : |b| ≤ u) (hφ : |sin φ| ≤ 100*u) :
    Sampling (252*C) g u b (fun r => P g r b φ) := by
  have hp (r : ℝ) (hr : r ∈ widths) : 0 < g.radius r :=
    lt_of_lt_of_le (by norm_num) (w.size _ hr).1
  have hu' := (abs_nonneg b).trans hu
  have hC' := zero_lt_one.trans_le hC
  refine ⟨fun r hr => P_edge (hp r hr) (s.rim _ hr).start _ _,P_steady s w hb φ,?_,?_⟩
  · intro r hr
    rw [P_height (hp r hr) (s.rim _ hr).start]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_pos (size_pos (hp r hr) b)]
    linarith only [mul_le_mul (size_small (w.size r hr) hb) hφ (abs_nonneg _) zero_le_two,
      hu,mul_le_mul_of_nonneg_right hC hu',hu']
  intro r hr t ht
  dsimp only
  rw [P_height (hp r hr) (s.rim _ hr).start,P_height (hp t ht) (s.rim _ ht).start,
    Real.dist_eq,add_sub_add_left_eq_sub,← sub_mul,abs_mul,← Real.dist_eq]
  refine (mul_le_mul (size_steady s w b r hr t ht) hφ (abs_nonneg _) (by positivity)).trans ?_
  linarith only [mul_nonneg (mul_nonneg hC'.le hu') (abs_nonneg (r-t))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
