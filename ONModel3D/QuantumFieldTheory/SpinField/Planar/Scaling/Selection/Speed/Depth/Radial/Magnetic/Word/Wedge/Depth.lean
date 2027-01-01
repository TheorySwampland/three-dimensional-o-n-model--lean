module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Prediction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose an intermediate integer radius by rounding up. Its separation gains an exponential factor while its depth remains at least half of the given rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge

open Filter Real Expense TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Survey (thickness)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Selection.Observation.Estimate
open TreeJet.Elevation (height)
open scoped Classical Topology

variable {ν : State} {L r d j m k n : ℕ} {p : Site}
    {M N W α C η σ ε b θ τ : ℝ}

theorem depth {b θ : ℝ} (hb : 0 < b) (ht : 0 < θ) (hc : 4*θ ≤ b) (m : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ (p : Site) (d : ℕ), Position m j d p → exp (b*j) ≤ d →
      ∃ r : ℕ, Position m j r p ∧ exp (b/2*j) ≤ r ∧ 16*r ≤ d ∧
        32*exp (θ*j)*r ≤ d ∧ (d:ℝ) ≤ exp (2*θ*j)*r := by
  filter_upwards [eventually_ge_atTop 1,polynomial ht 64 0,
    polynomial (half_pos hb) ((width m:ℝ)*32) 4] with j hj he hs p d h hd
  have he' : 64 ≤ exp (θ*j) := by simpa using he
  let x := exp (-(2*θ)*j) * d
  let r : ℕ := ⌈x⌉₊
  have hl : exp (b/2*j) ≤ x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) j)]
  have hx : 1 ≤ x := (one_le_exp (by positivity : 0 ≤ b/2*j)).trans hl
  have hr₀ : x ≤ r := Nat.le_ceil _
  have hr₁ : (r:ℝ) ≤ 2*x := (Nat.ceil_lt_add_one (zero_le_one.trans hx)).le.trans
    (by linarith only [hx])
  have h₂ : (d:ℝ) = exp (2*θ*j)*x := by
    rw [show x = exp (-(2*θ)*j)*d from rfl,← mul_assoc,← exp_add,neg_mul,add_neg_cancel,
      exp_zero,one_mul]
  have h₃ : 32*exp (θ*j)*r ≤ d := by
    refine (mul_le_mul_of_nonneg_left hr₁ (by positivity : 0 ≤ 32*exp (θ*j))).trans ?_
    rw [← mul_assoc,h₂,show 2*θ*j = θ*j + θ*j by ring,exp_add]
    exact mul_le_mul_of_nonneg_right
      ((show 32*exp (θ*j)*2 = 64*exp (θ*j) by ring).le.trans
        (mul_le_mul_of_nonneg_right he' (exp_pos _).le)) (zero_le_one.trans hx)
  have hr : 16*r ≤ d := by
    exact_mod_cast (mul_le_mul_of_nonneg_right
      (by linarith only [he'] : 16 ≤ 32*exp (θ*j)) (Nat.cast_nonneg (α := ℝ) r)).trans h₃
  have h₄ : width m * (32*thickness 4 j) ≤ r := by
    rw [thickness,max_eq_right hj,← mul_assoc]
    exact_mod_cast hs.trans (hl.trans hr₀)
  exact ⟨r,h.subposition (by omega) h₄,hl.trans hr₀,hr,h₃,
    h₂.trans_le (mul_le_mul_of_nonneg_left hr₀ (exp_pos _).le)⟩

theorem gain (hα : 0 < α) (h : Position m j d p) (L : ℕ)
    (h₁ : 32*exp (θ*j)*r ≤ d) :
    Single.gain α (r*width L) (height L d) ≤ exp (-(α*θ)*j) := by
  obtain ⟨hd,_,he⟩ := Price.drop (L := L) h
  have hx : exp (θ*j) * ((r*width L:ℕ):ℝ) ≤ (height L d:ℝ) := by
    have hp := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) (width L))
    have he' : (d:ℝ)*width L ≤ 32*height L d := by exact_mod_cast he
    rw [Nat.cast_mul]
    linarith only [hp,he']
  have hb : ((r*width L:ℕ):ℝ) / height L d ≤ exp (-(θ*j)) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hd),exp_neg,← div_eq_inv_mul,le_div_iff₀ (exp_pos _),
      mul_comm]
    exact hx
  refine (rpow_le_rpow (by positivity) hb hα.le).trans_eq ?_
  rw [← exp_mul]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge
end
