module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection.Bounds
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniformly valid numerical inequalities on the retained interval. All fixed constants enter only the threshold on the integer depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost

open Filter Real TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {k j m : ℕ} {a b c H D ε σ : ℝ}

namespace Rate

structure Late (t : Rate k) (j : ℕ) : Prop where
  gap : t.s j * (64*t.B j^2) ≤ t.r j
  transfer : 4*t.M j*t.η j ≤ t.E j
  self : ((k:ℝ)+1)*t.η j ≤ t.E j

variable (t : Rate k)

theorem late : ∀ᶠ j : ℕ in atTop, t.Late j := by
  filter_upwards [Leaf.absorb t.shrink 64,
    Adjust.save (show t.decay < t.power/2 - t.cap by linarith only [t.small,t.price,t.large]) 4,
    Adjust.save (show t.decay < t.power/2 by linarith only [t.small,t.price,t.large]) ((k:ℝ)+1)]
    with j hg ht hs
  refine ⟨?_,?_,hs⟩
  · rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_right hg (mul_nonneg (show 0 ≤ t.s j from (exp_pos _).le)
      (sq_nonneg (t.B j)))).trans_eq ?_
    rw [s,r,B,Arm.test,Arm.test,← exp_natCast_mul,← exp_add,← exp_add]
    congr 1
    push_cast
    ring
  rw [M,η,mul_assoc,← exp_add,show t.cap*j+ -(t.power/2)*j =
    -(t.power/2-t.cap)*j by ring]
  exact ht

def Late.bounds {t : Rate k} (h : t.Late j) : Projection.Bounds k where
  r := t.r j
  s := t.s j
  M := t.M j
  B := t.B j
  η := t.η j
  E := t.E j
  τ := t.τ j
  small := (exp_pos _).le
  order := t.radius j
  unit := TreeJet.test_le t.positive k j
  gap := h.gap
  size := one_le_exp_iff.mpr (mul_nonneg
    (mul_nonneg (by norm_num) t.positive.le) (Nat.cast_nonneg _))
  room := t.base j
  price := (exp_pos _).le
  cheap := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr t.decay_pos.le) (Nat.cast_nonneg _))
  transfer := h.transfer
  self := h.self
  error := (exp_pos _).le
  lower := t.lower j

theorem precision (C : ℝ) : ∀ᶠ j : ℕ in atTop,
    (C*t.τ j)*(t.M j*t.M j) ≤ t.E j/4 := by
  filter_upwards [Adjust.save
    (show t.decay < t.power+10-2*t.cap by linarith only [t.small,t.price,t.large]) (4*C)]
    with j hj
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
  refine le_trans (le_of_eq ?_) hj
  rw [τ,M,show -(t.power+10-2*t.cap)*j = -(t.power+10)*j + (t.cap*j+t.cap*j) by ring,
    exp_add,exp_add]
  ring

theorem raw (j : ℕ) : t.M j*exp (-t.power*j) ≤ t.η j := by
  rw [M,η,← exp_add,exp_le_exp,← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [t.large,t.price]) (Nat.cast_nonneg _)

theorem price_fixed (C : ℝ) : ∀ᶠ j : ℕ in atTop, C ≤ t.M j :=
  Leaf.absorb t.cap_pos C

theorem scaled (C : ℝ) : ∀ᶠ j : ℕ in atTop, exp (2*t.high*j)*C ≤ t.B j := by
  filter_upwards [Leaf.absorb t.positive C] with j hj
  refine (mul_le_mul_of_nonneg_left hj (exp_pos _).le).trans_eq ?_
  rw [B,← exp_add]
  congr 1
  ring

end Rate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost
end
