module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost.Account
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection.Construct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Convert the two physical bounds on an inverse root to the four bounds used in the common outer projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost

open Critical Filter Real TreeJet WordJet PowerSeries
open Stress.Fixed Stress.Fixed.Construction
open Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Selection.Observation.Estimate
open scoped Classical Topology

variable {ν : State} {α C M H X Z : ℝ} {ρ : Spacing}
    {j k m L R d D D' : ℕ}

variable {t : Rate k} {σ c B H₀ U a b : ℝ} {z : Direction}
    (h : Account t j σ c B Z H₀ U)
local notation "q" => h.late.bounds
local notation "J" => (j+1)

theorem Rate.Late.factor (l : t.Late j) (hs : exp (2*t.high*j)*U ≤ t.B j)
    (hv : Value t j Z a b z)
    (hp : testNorm k (t.r j) z * Wedge.unit ν L d ≤ U) :
    Projection.Factor ν l.bounds L d j t.high Z t.power U z := by
  refine ⟨hv.raw,?_,(mul_le_mul_of_nonneg_right hv.small (exp_pos _).le).trans (t.raw j),hp⟩
  rw [Wedge.scale,mul_div_assoc,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hp (exp_pos _).le).trans hs

theorem Account.factor (hv : Value t J Z a b z)
    (hp : testNorm k (t.r J) z * Wedge.unit ν L d ≤ U) :
    Projection.Factor ν q L d J t.high Z t.power U z :=
  h.late.factor h.scale hv hp

include h in
theorem Account.child_fee (hc : 0 < c) :
    exp (-c*((j+1:ℕ):ℝ))*Leaf.defect k B ≤ t.E J := by
  have hi : exp (-c*((j+1:ℕ):ℝ)) ≤ exp (-c*j) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (Nat.le_succ _))
      (neg_nonpos.mpr hc.le))
  have he := h.single
  have hd : 0 ≤ Leaf.defect k B := by unfold Leaf.defect; positivity
  exact (mul_le_mul_of_nonneg_right hi hd).trans
    ((le_mul_of_one_le_left (mul_nonneg (exp_pos _).le hd)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans
      (he.trans (half_le_self (exp_pos _).le)))

include h in
theorem Account.parent_fee :
    ((k:ℝ)+1)*(exp (-c*j)*Leaf.defect k B)+
      2*((k:ℝ)+1)*t.τ J*t.M J ≤ t.E J := by
  have hu : 1 ≤ t.M J := (q).size.trans (q).room
  have hn := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (zero_le_one.trans hu) hu)
    (mul_nonneg (by positivity : 0 ≤ (k:ℝ)+1) (exp_pos (-(t.power+10)*((j+1:ℕ):ℝ))).le)
  change ((k:ℝ)+1)*t.τ J*t.M J ≤ _ at hn
  linarith only [h.single,hn.trans h.precise]

theorem half (k : ℕ) : Wedge.tolerance k ≤ 1/2 := by
  rw [Wedge.tolerance,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) k])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost
end
