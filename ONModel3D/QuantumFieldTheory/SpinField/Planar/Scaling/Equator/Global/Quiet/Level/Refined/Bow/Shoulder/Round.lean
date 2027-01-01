module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Peak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Polar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Identify an extremal projection with the corresponding
polar cap by comparison with a full circle of centres. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder

open Real Set
open Bow.Fan (along Data)
open Latitude (widths)

variable {θ d r b : ℝ} {x : ℂ}

theorem longitude (x : ℂ) (φ : ℝ) : along x φ = ‖x‖*cos (φ-x.arg) := by
  rw [along,cos_sub,mul_add,← mul_assoc,← mul_assoc,mul_right_comm ‖x‖ (cos φ),
    mul_right_comm ‖x‖ (sin φ),Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]

theorem outer_disk (h : Data θ d r) (he : along x b = ‖x‖) :
    x ∈ cap (θ,r) d b ↔ x ∈ polar (θ,r) (r+d) := by
  have hd : d ∈ Icc (0:ℝ) (1/100) := ⟨h.turn.1.le,by linarith only [h.turn.2]⟩
  change _ ↔ x ∈ polar (θ,r) ((θ,r).2+d)
  rw [← upper_eq (z := (θ,r)) h.radius hd]
  constructor
  · intro hx
    obtain ⟨φ,hφ,hh⟩ := reaches x
    exact ⟨φ,hφ,transport h (by rw [he,longitude x φ,hh,mul_one]) hx⟩
  rintro ⟨φ,_,hx⟩
  exact transport h (by rw [he]; exact (abs_le.mp (along_bound x φ)).2) hx

theorem inner_disk (h : Data θ d r) (he : along x b = -‖x‖) :
    x ∈ cap (θ,r) d b ↔ x ∈ polar (θ,r) (r-d) := by
  have hd : d ∈ Icc (0:ℝ) (1/100) := ⟨h.turn.1.le,by linarith only [h.turn.2]⟩
  change _ ↔ x ∈ polar (θ,r) ((θ,r).2-d)
  rw [← lower_eq (z := (θ,r)) h.radius hd]
  constructor
  · intro hx φ _
    exact transport h (by rw [he]; exact (abs_le.mp (along_bound x φ)).1) hx
  intro hx
  have hi : x.arg+π ∈ Icc 0 (2*π) := ⟨by linarith only [Complex.neg_pi_lt_arg x],
    by linarith only [Complex.arg_le_pi x]⟩
  exact transport h (by rw [he,longitude x (x.arg+π),add_sub_cancel_left,cos_pi,mul_neg_one])
    (hx _ hi)

theorem outer_bigger (h : Data θ d r) (b : ℝ) :
    cap (θ,r) d b ⊆ polar (θ,r) (r+d) := by
  intro x hx
  exact (outer_disk h (show along x x.arg = ‖x‖ by
    rw [longitude,sub_self,cos_zero,mul_one])).mp
    (transport h (by rw [longitude x x.arg,sub_self,cos_zero,mul_one]; exact (abs_le.mp (along_bound x b)).2) hx)

theorem inner_smaller (h : Data θ d r) (b : ℝ) :
    polar (θ,r) (r-d) ⊆ cap (θ,r) d b := by
  intro x hx
  have he : along x (x.arg+π) = -‖x‖ := by
    rw [longitude,add_sub_cancel_left,cos_pi,mul_neg_one]
  exact transport h (by rw [he]; exact (abs_le.mp (along_bound x b)).1)
    ((inner_disk h he).mpr hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder
end
