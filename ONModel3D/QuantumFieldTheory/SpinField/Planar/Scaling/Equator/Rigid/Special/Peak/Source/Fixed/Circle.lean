module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Fixed.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Fixed.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For fixed outer truncation, a compact annulus contains all active
centers. Its buffer also contains every translated local chart
that can see such a center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed

open Real Set Metric
open Motion
open Final.Raw (Tile Patch)
open QFTInfra.Foundation (Point)

variable {t s u h K A B : ℝ} {x y : Point 2}

open Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Source.Lattice (Window)
open Equator.Quiet.Profile.Insertion (Frame cut cut_one cut_mem cut_smooth cut_compact cut_zero)
open scoped Topology

variable {F : Frame} {w : Window} {n ε b C : ℝ}
structure Circle (K s n : ℝ) : Prop where
  high : 1 ≤ K
  curve : s ∈ Icc K⁻¹ K
  support : ∀ x : Point 2, Cap.window n (atPoint s x) ≠ 0 →
    2*K⁻¹ ≤ ‖x‖ ∧ ‖x‖ ≤ K/2

theorem circle (hk : 1 ≤ K) (n : ℝ) :
    ∃ R ≥ K, ∀ s ∈ Icc K⁻¹ K, Circle R s n := by
  obtain ⟨H⟩ := window_bound n
  let R := max K (max (2*K/H.δ) (2*K*H.R))
  have hl : K ≤ R := le_max_left ..
  have ha : 2*K/H.δ ≤ R := (le_max_left ..).trans (le_max_right ..)
  have hb : 2*K*H.R ≤ R := (le_max_right ..).trans (le_max_right ..)
  have hp := zero_lt_one.trans_le hk
  have hr := hp.trans_le hl
  refine ⟨R,hl,fun s hs => ⟨hk.trans hl,⟨?_,hs.2.trans hl⟩,?_⟩⟩
  · refine le_trans ?_ hs.1
    simpa only [one_div] using one_div_le_one_div_of_le hp hl
  intro x hx
  obtain ⟨h₁,h₂⟩ := Diagonal.active_radius H hx
  have he : ‖atPoint s x‖ = √s * ‖x‖ := by
    rw [atPoint,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (sqrt_nonneg _)]
  rw [he] at h₁ h₂
  have hh := sqrt_bounds hk hs
  have hm := h₁.trans (mul_le_mul_of_nonneg_right hh.2 (norm_nonneg x))
  have ht := (mul_le_mul_of_nonneg_right hh.1 (norm_nonneg x)).trans h₂
  rw [inv_mul_le_iff₀ hp] at ht
  constructor
  · rw [← div_eq_mul_inv,div_le_iff₀ hr,← mul_le_mul_iff_right₀ hp]
    linarith only [(div_le_iff₀ H.gap).mp ha,mul_le_mul_of_nonneg_left hm hr.le]
  linarith only [ht,hb]

theorem Circle.active (e : Circle K s n) {x : Point 2}
    (hx : value F w t s ε n h u x ≠ 0) : 2*K⁻¹ ≤ ‖x‖ ∧ ‖x‖ ≤ K/2 :=
  e.support x fun hw => hx (by simp only [value,Lattice.outer,hw,zero_mul])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed
end
