module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Overflow.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Denominator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare the two true letter lengths by the same wall lower and upper estimates for a central spin. Only a fixed constant is charged. -/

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

def Relative (ν : State) (H : ℝ) :=
  ∀ L R : ℕ, 1 ≤ L → L ≤ R → leg ν R ≤ H*leg ν L

theorem relative (h : Growth ν α C) : ∃ H > (0:ℝ), Relative ν H := by
  obtain ⟨V,hV,hp⟩ := Thermal.Exclusion.Wall.Prediction.pin Current.bounded_twist
  obtain ⟨B,hB,hc⟩ := Single.center_upper h hV hp
  have hC := h.constant_pos
  refine ⟨(40*C*V)*V*B,by positivity,fun L R hL hR => ?_⟩
  have hu := Single.spin_lower h hV hp (hL.trans hR) 0
  have hh := Single.prediction_compare hV hp hL hR (coordinate_bounded 0 0)
    ((Single.spin_local L).support 0)
  refine hu.trans ?_
  rw [mul_assoc (40*C*V),mul_assoc (40*C*V)]
  exact mul_le_mul_of_nonneg_left (hh.trans
    ((mul_le_mul_of_nonneg_left (Single.spin_upper hc hL 0) hV.le).trans_eq
      (mul_assoc ..).symm)) (by positivity)

def ratio (C H M : ℝ) (ρ : Spacing) := 2*(C*(2/ρ.val))*M*H

theorem price (ha : Growth ν α C) (hH : 0 < H) (hrel : Relative ν H) (hm : 0 ≤ M)
    (hL : 1 ≤ L) (hr : L ≤ R) (hd : 0 < d) (hl : d*width L ≤ D*width R)
    (hh : ((D*width R:ℕ):ℝ) ≤ (2/ρ.val)*((d*width L:ℕ):ℝ))
    (hp : leg ν (D*width R) ≤ M*X*leg ν R)
    (_hz : 0 ≤ Z) (hu : Z ≤ 2*X⁻¹) :
    Z * Wedge.unit ν L d ≤ ratio C H M ρ := by
  have h₁ := leg_pos ha.free L
  have h₂ := leg_pos ha.free R
  have h₃ := leg_pos ha.free (D*width R)
  have hX := pos_of_mul_pos_right (pos_of_mul_pos_left (h₃.trans_le hp) h₂.le) hm
  have hv := Expense.compare ha (Nat.mul_pos hd (width_pos L)) hl hh
  have hC := ha.constant_pos
  have hρ := ρ.property
  have he := hp.trans (mul_le_mul_of_nonneg_left (hrel L R hL hr) (by positivity))
  rw [Wedge.unit,← mul_div_assoc,div_le_iff₀ h₁]
  refine (mul_le_mul hu
    (hv.trans (mul_le_mul_of_nonneg_left he (mul_nonneg hC.le (div_nonneg zero_le_two hρ.le))))
      (leg_pos ha.free _).le (by positivity)).trans_eq ?_
  unfold ratio
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost
end
