module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Flat.Layer
import Mathlib.Tactic.Linarith

/-! # Critical rectangular transfer estimates without any alphabet factor -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Flat

open StatisticalMechanics PhaseDiagram
open Cylinder.High (Torus)
open Filter
open scoped ComplexOrder Topology Matrix.Norms.L2Operator


open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Recovery.Plane.Pressure (critical)

def pressure : ℝ := Cylinder.Excess.bulk 2 betaChi

def area (b d : ℕ+) : ℝ := (b.val:ℝ) * d.val * pressure

variable (L b d : ℕ+)

theorem volume : (L.val:ℝ) * area b d ≤ Real.log (full betaChi L b d) := by
  rw [area,pressure,← mul_assoc,← mul_assoc]
  exact log_lower betaChi_pos.le critical L b d

theorem log_Z_tendsto :
    Tendsto (fun n => Real.log (Z n L b d)) atTop (𝓝 (Real.log (full betaChi L b d))) :=
  (Z_tendsto L b d).log (full_pos betaChi L b d).ne'

/-- First enlarge the time period at a fixed finite cross section.
This avoids any dimensional loss when the angular alphabet is refined. -/
theorem log_norm_lower {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, area b d - δ ≤ Real.log ‖layer n b d‖ := by
  obtain ⟨k,hk⟩ := exists_nat_gt
    (max 0 ((Real.log (full betaChi 1 b d) - area b d + 2) / δ))
  obtain ⟨hk₀,hk₁⟩ := max_lt_iff.mp hk
  rw [div_lt_iff₀ hδ] at hk₁
  let R : ℕ+ := ⟨1+k,by omega⟩
  have hR := volume R b d
  rw [show (R.val:ℝ) = 1+(k:ℝ) by simp [R]] at hR
  filter_upwards [(log_Z_tendsto 1 b d).eventually
      (ge_mem_nhds (lt_add_one (Real.log (full betaChi 1 b d)))),
    (log_Z_tendsto R b d).eventually
      (le_mem_nhds (sub_one_lt (Real.log (full betaChi R b d))))] with n h₁ h₂
  have h := Real.log_le_log (Z_pos n R b d) (Z_ratio n 1 b d k)
  rw [Real.log_mul (Z_pos n 1 b d).ne' (pow_pos (layer_norm_pos n b d) _).ne',
    Real.log_pow] at h
  apply le_of_mul_le_mul_left _ hk₀
  linarith only [h,hR,h₁,h₂,hk₁]

theorem log_norm_bound (n : ℕ) :
    (L.val:ℝ) * Real.log ‖layer n b d‖ ≤ Real.log (Z n L b d) := by
  have h := Real.log_le_log (pow_pos (layer_norm_pos n b d) _) (layer_pow_le n L b d)
  rwa [Real.log_pow] at h

/-- The ordinary periodic volume and the leading eigenvalue are both
controlled on the same finite angular grid. -/
theorem critical_bounds {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) :
    ∀ᶠ R in Cylinder.Shape.widths, ∀ L b d : ℕ+, R ≤ L → R ≤ b → R ≤ d →
      L.val ≤ C*R.val → b.val ≤ C*R.val → d.val ≤ C*R.val →
      ∀ᶠ n in atTop,
        (L.val:ℝ)*area b d - ε*R.val ≤ (L.val:ℝ)*Real.log ‖layer n b d‖ ∧
        (L.val:ℝ)*Real.log ‖layer n b d‖ ≤ Real.log (Z n L b d) ∧
        Real.log (Z n L b d) ≤ (L.val:ℝ)*area b d + ε*R.val := by
  filter_upwards [log_upper betaChi_pos.le critical (half_pos hε) hC] with
    R hR L b d hL hb hd h₁ h₂ h₃
  have hp : (0:ℝ) < L.val := by exact_mod_cast L.pos
  have hr : (0:ℝ) < R.val := by exact_mod_cast R.pos
  have hz : Real.log (full betaChi L b d) < L.val * area b d + ε*R.val := by
    refine lt_of_le_of_lt (hR L b d hL hb hd h₁ h₂ h₃) ?_
    rw [area, pressure, ← mul_assoc (L.val:ℝ) _ (Cylinder.Excess.bulk 2 betaChi),
      ← mul_assoc (L.val:ℝ) _ (d.val:ℝ)]
    gcongr
    exact half_lt_self hε
  filter_upwards [log_norm_lower b d (show 0 < ε*R.val/L.val by positivity),
    (log_Z_tendsto L b d).eventually (ge_mem_nhds hz)] with n hn hn'
  refine ⟨?_,log_norm_bound L b d n,hn'⟩
  have hs := mul_le_mul_of_nonneg_left hn hp.le
  rw [mul_sub,mul_div_cancel₀ _ hp.ne'] at hs
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Flat
end
