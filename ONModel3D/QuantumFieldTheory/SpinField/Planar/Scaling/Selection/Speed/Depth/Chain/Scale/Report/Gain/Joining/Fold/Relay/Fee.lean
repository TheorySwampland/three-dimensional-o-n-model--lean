module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Price.Quote
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Use the same unperturbed prices for every starting cut of one finite chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay

open Finset PowerSeries WordJet TreeJet
open Network Critical NonGaussian MeasureTheory
open Network.Flow.Mark (Book)
open scoped Classical

structure Fee (κ : Type) [Fintype κ] where
  ν : ProbabilityMeasure (SpinConfiguration 2)
  book : Book κ
  D : ℝ
  A₀ : ℝ
  C₀ : ℝ
  q : ℝ
  a : Arm.Rate
  u : Setting ν book D A₀ C₀ q a
  k : ℕ
  m : ℕ
  r : ℝ
  η : ℝ
  ξ : ℝ
  W : ℝ
  B : ℝ
  small : 0 ≤ η
  positive : 0 ≤ ξ
  unit : ξ ≤ 1
  scale : 1 ≤ B
  level : u.M ≤ W
  cover : (Fintype.card κ:ℝ)*(5*(u.M+2)) ≤ W
  grow : 3+Fintype.card κ*W^2 ≤ B
  errors : Mark.Error κ k m η u.H u.cap 0 1 B u.β u.M u.surcharge u.Z ξ

namespace Fee

variable {κ : Type} [Fintype κ] (d : Fee κ) {n : ℕ}

theorem allowance (h : n ≤ d.m) :
    Mark.allowance d.η d.u.H d.u.cap 0 d.B n ≤ d.B^n := by
  have h₁ := d.u.tuning
  have h₂ := d.u.reserve
  have hp := Mark.allowance_ge (n := n) d.small h₁.weight h₁.cap (le_refl 0) d.scale
  have hx : 0 ≤ Mark.allowance d.η d.u.H d.u.cap 0 d.B n :=
    (mul_nonneg d.small (pow_nonneg (zero_le_one.trans d.scale) _)).trans hp
  have hM := d.u.first
  have hE := Scalar.entrance_ge κ hM
  have hs := le_mul_of_one_le_left hx hE
  have ht := le_mul_of_one_le_left (hx.trans hs) hM
  have hu := le_mul_of_one_le_left (hx.trans (hs.trans ht))
    (le_add_of_nonneg_right h₂.room.le)
  exact hs.trans (ht.trans (hu.trans ((d.errors.first n h).trans
    (d.unit.trans (one_le_pow₀ d.scale)))))

def defect := d.u.surcharge*(d.u.Z*d.η)

theorem defect_nonneg : 0 ≤ d.defect :=
  mul_nonneg d.u.surcharge_nonneg (mul_nonneg (zero_le_one.trans d.u.error) d.small)

theorem prediction (h : n ≤ d.m) : d.η*n*d.B^n ≤ d.ξ := by
  have hb := d.scale
  have he := d.small
  refine le_trans ?_ ((le_add_of_nonneg_left
    (show 0 ≤ d.η*(1*d.B^d.m) by positivity)).trans d.errors.branch)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) he)
    (pow_le_pow_right₀ hb h) (by positivity) (by positivity)

end Fee

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay
end
