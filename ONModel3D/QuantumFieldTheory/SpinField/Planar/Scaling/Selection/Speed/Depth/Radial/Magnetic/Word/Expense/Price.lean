module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Prediction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Take sufficiently many coarse layers at a time. A fixed small clipping tolerance then costs only a multiple of the magnetic ratio between the two scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

open Critical Filter Real
open NonGaussian (betaChi)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Equator.Window.Ramp.Budget.Plan.Scale (Growth State leg leg_pos)
open Equator.Window.Ramp.Budget.Trial.Relay (FirstRate)
open TreeJet.Elevation (height)
open Selection.Observation.Estimate.Single (leg_le)
open scoped Classical Topology

variable {ν : State} {m j d r L n : ℕ} {α C ε : ℝ} {p : Site}

structure Price (ν : State) (m : ℕ) (ε : ℝ) where
  exponent : ℝ
  C : ℝ
  growth : Growth ν exponent C
  W : ℝ
  bound : 1 ≤ W
  wired : ∀ (o : Site) (s d : ℕ), 1 ≤ s → s ≤ d → FirstRate ν o s d W
  positive : 0 < ε
  q : ℕ
  jump : 16 ≤ width m^q
  charge : 64*W*C+1 ≤ exp (ε*q)
  δ : ℝ
  tolerance : 0 < δ
  small : δ ≤ 1/2
  paid : 4*δ*(C*(2*(width m:ℝ)^q)) ≤ 1

theorem price (h : Growth ν α C) (hm : 1 < width m) (he : 0 < ε) :
    Nonempty (Price ν m ε) := by
  obtain ⟨W,hW,hf⟩ := Equator.Window.Ramp.Budget.Trial.Wired.first_of_twist h
    Current.bounded_twist
  have ha := tendsto_pow_atTop_atTop_of_one_lt hm
  have hb := (Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop he))
  obtain ⟨q,hq,hc⟩ := ((ha.eventually_ge_atTop 16).and
      (hb.eventually_ge_atTop (64*W*C+1))).exists
  let D := C * (2 * (width m:ℝ)^q)
  have hC := h.constant_pos
  have hw := width_pos m
  have hD : 0 < D := by unfold D; positivity
  let δ := min (1/2) (1/(4*D))
  refine ⟨α,C,h,W,hW,hf,he,q,hq,hc,δ,lt_min (by norm_num) (by positivity),
    min_le_left ..,?_⟩
  change 4 * δ * D ≤ 1
  rw [mul_comm 4,mul_assoc]
  exact (le_div_iff₀ (by positivity : 0 < 4*D)).mp (min_le_right ..)

theorem compare (h : Growth ν α C) (hr : 1 ≤ r) (hrd : r ≤ d)
    {Z : ℝ} (hz : (d:ℝ) ≤ Z*r) : leg ν r ≤ C * Z * leg ν d :=
  (leg_le h hr hrd).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((div_le_iff₀ (Nat.cast_pos.mpr hr)).mpr hz) h.constant_pos.le)
    (leg_pos h.free _).le)

namespace Price

variable (w : Price ν m ε)

def step := width m ^ w.q

theorem wide : 16 ≤ w.step := w.jump

theorem drop (h : Position m j d p) :
    0 < height L d ∧ height L d ≤ d*width L ∧ d*width L ≤ 32 * height L d := by
  have hd := h.room.minimum
  refine ⟨Nat.mul_pos (by omega) (width_pos _),Nat.mul_le_mul_right _ (Nat.div_le_self ..),?_⟩
  rw [height,← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem ratio (h : Position m j d p) (hr : 0 < r) (hs : 16*r ≤ d)
    (hd : d ≤ 2*w.step*r) (L : ℕ) :
    (2 * (w.W * leg ν (height L d) / leg ν (r*width L)) + 4*w.δ) *
      leg ν (r*width L) ≤ exp (ε*w.q) * leg ν (d*width L) := by
  obtain ⟨h₁,h₂,h₃⟩ := drop (L := L) h
  have h₄ := compare w.growth h₁ h₂ (show ((d*width L:ℕ):ℝ) ≤
    32 * (height L d:ℝ) by exact_mod_cast h₃)
  have h₅ : (d*width L : ℕ) ≤ 2 * width m^w.q * (r*width L) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hd
  have hr' : 1 ≤ r*width L := Nat.mul_pos hr (width_pos _)
  have he := compare w.growth hr' (Nat.mul_le_mul_right _ (by omega : r ≤ d))
    (show ((d*width L:ℕ):ℝ) ≤ 2 * (width m:ℝ)^w.q * ((r*width L:ℕ):ℝ) by exact_mod_cast h₅)
  have h₆ := leg_pos w.growth.free (d*width L)
  have h₇ := leg_pos w.growth.free (r*width L)
  rw [add_mul,mul_assoc 2,div_mul_cancel₀ _ h₇.ne']
  have hW := w.bound
  have ht := w.tolerance
  linarith only [mul_le_mul_of_nonneg_left h₄ (show 0 ≤ w.W by linarith),
    mul_le_mul_of_nonneg_left he ht.le,mul_le_mul_of_nonneg_right w.paid h₆.le,
    mul_le_mul_of_nonneg_right w.charge h₆.le]

end Price

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
