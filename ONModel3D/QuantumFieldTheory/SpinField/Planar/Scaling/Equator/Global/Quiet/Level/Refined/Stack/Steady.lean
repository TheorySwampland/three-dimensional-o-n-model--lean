module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Marker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform variation of the direction and offset radius. -/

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

theorem size_le (g : Chart) (r b : ℝ) (hr : 0 < g.radius r) :
    g.radius r ≤ size g r b := by
  rw [size,Real.le_sqrt hr.le (by positivity)]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem size_small (hr : g.radius r ∈ Icc (2/25:ℝ) (1/2)) (hb : |b| ≤ 1) :
    size g r b ≤ 2 := by
  rw [size,sqrt_le_iff]
  have h₁ := pow_le_pow_left₀ (show 0 ≤ g.radius r by linarith only [hr.1]) hr.2 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at h₂
  exact ⟨zero_le_two,by linarith only [h₁,h₂]⟩

private theorem size_diff (hr : 0 < g.radius r) (ht : 0 < g.radius t) (b : ℝ) :
    size g r b - size g t b ≤ |g.radius r - g.radius t| := by
  apply le_of_mul_le_mul_right _ (add_pos (size_pos hr b) (size_pos ht b))
  calc
    _ = (g.radius r - g.radius t)*(g.radius r + g.radius t) := by
      have h₁ : size g r b ^ 2 = g.radius r^2 + b^2 := sq_sqrt (by positivity)
      have h₂ : size g t b ^ 2 = g.radius t^2 + b^2 := sq_sqrt (by positivity)
      linarith only [h₁,h₂]
    _ ≤ _ := mul_le_mul (le_abs_self _) (add_le_add (size_le g r b hr) (size_le g t b ht))
      (add_pos hr ht).le (abs_nonneg _)

theorem size_steady (s : Sweep C h X Y g) (w : Wide θ g) (b : ℝ) :
    Steady C (fun r => size g r b) := by
  intro r hr t ht
  have hp : 0 < g.radius r := lt_of_lt_of_le (by norm_num) (w.size _ hr).1
  have hq : 0 < g.radius t := lt_of_lt_of_le (by norm_num) (w.size _ ht).1
  refine le_trans ?_ (s.radius r hr t ht)
  rw [Real.dist_eq,Real.dist_eq,abs_le]
  exact ⟨by linarith only [size_diff hq hp b,abs_sub_comm (g.radius t) (g.radius r)],
    size_diff hp hq b⟩

theorem ray_steady (s : Sweep C h X Y g) (w : Wide θ g) :
    Steady (50*C) (ray g) := by
  intro r hr t ht
  have hp : 0 < g.radius r := lt_of_lt_of_le (by norm_num) (w.size _ hr).1
  have hq : 0 < g.radius t := lt_of_lt_of_le (by norm_num) (w.size _ ht).1
  have he (u : ℝ) (hu : 0 < g.radius u) :
      g.radius u • ray g u = g.start u - g.center u :=
    smul_inv_smul₀ hu.ne' _
  have hi : g.radius r • (ray g r - ray g t) =
      (g.start r - g.start t) - (g.center r - g.center t) +
      (g.radius t - g.radius r) • ray g t := by
    rw [smul_sub,sub_smul,he r hp,he t hq]
    abel
  apply le_of_mul_le_mul_left _ hp
  rw [dist_eq_norm,← Real.norm_of_nonneg hp.le,← norm_smul,hi,Real.norm_of_nonneg hp.le]
  refine (norm_add_le ..).trans ((add_le_add (norm_sub_le ..) le_rfl).trans ?_)
  rw [norm_smul,ray_unit hq (s.rim t ht).start,mul_one,
    ← dist_eq_norm,← dist_eq_norm,← dist_eq_norm,dist_comm (g.radius t)]
  have hh := s.radius r hr t ht
  linarith only [s.start r hr t ht,s.center r hr t ht,hh,dist_nonneg.trans hh,
    mul_le_mul_of_nonneg_right (w.size r hr).1
      (dist_nonneg.trans hh : 0 ≤ C*|r-t|)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
