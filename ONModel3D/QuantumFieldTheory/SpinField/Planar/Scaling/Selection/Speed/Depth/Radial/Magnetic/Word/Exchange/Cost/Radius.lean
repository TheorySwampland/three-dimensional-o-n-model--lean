module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Station.Distance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Both reference lengths are comparable to the common observation radius in true lattice units. The upper bound is uniform in the two adjacent depths. -/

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

open Recovery.Layer.Band.Tree (width_combine)

theorem ratio_upper {a : Signal.Mark} (hd : 1 ≤ Layout.diameter ρ a) :
    (a.2.1:ℝ) ≤ (2/ρ.val)*Layout.diameter ρ a := by
  have h₁ : ρ.val * a.2.1 < (Layout.diameter ρ a:ℝ)+1 := Nat.lt_floor_add_one _
  have h₂ : (1:ℝ) ≤ Layout.diameter ρ a := Nat.one_le_cast.mpr hd
  rw [div_mul_eq_mul_div,le_div_iff₀ ρ.property]
  linarith only [h₁,h₂]

theorem child (ha : Growth ν α C) (hH : 0 < H) (hrel : Relative ν H) (hm : 0 ≤ M)
    (hL : 1 ≤ L) (hd : 0 < d) (hl : 4*d ≤ D')
    (hh : (D':ℝ) ≤ (2/ρ.val)*d)
    (hp : leg ν (D'*width L) ≤ M*X*leg ν L)
    (hz : 0 ≤ Z) (hu : Z ≤ 2*X⁻¹) :
    Z * Wedge.unit ν L d ≤ ratio C H M ρ := by
  refine price ha hH hrel hm hL le_rfl hd (Nat.mul_le_mul_right _ (by omega)) ?_ hp hz hu
  rw [Nat.cast_mul,Nat.cast_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)

theorem parent (ha : Growth ν α C) (hH : 0 < H) (hrel : Relative ν H) (hm : 0 ≤ M)
    (hL : 1 ≤ L) (hd : 0 < d) (h : Station.Distance m d D D') (hD : 1 ≤ D)
    (hh : (D':ℝ) ≤ (2/ρ.val)*d)
    (hp : leg ν (D*width (combine m L)) ≤ M*X*leg ν (combine m L))
    (hz : 0 ≤ Z) (hu : Z ≤ 2*X⁻¹) :
    Z * Wedge.unit ν L d ≤ ratio C H M ρ := by
  have hd' : d ≤ width m*D := by
    have ht := h.upper
    have he := h.wide
    have h₁ := Nat.le_mul_of_pos_right (width m) hD
    rw [Nat.mul_add,Nat.mul_one] at ht
    omega
  have he : D*width (combine m L) = width m*D*width L := by rw [width_combine]; ring
  have h₀ : L ≤ combine m L := Nat.le_add_left ..
  refine price ha hH hrel hm hL h₀ hd
    ((Nat.mul_le_mul_right _ hd').trans_eq he.symm) ?_ hp hz hu
  rw [he,Nat.cast_mul (width m*D),Nat.cast_mul d,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr h.lower).trans hh) (Nat.cast_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost
end
