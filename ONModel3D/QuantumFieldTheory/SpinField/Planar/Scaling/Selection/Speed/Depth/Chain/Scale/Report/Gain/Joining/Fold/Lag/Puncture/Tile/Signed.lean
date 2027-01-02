module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Membership
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith

/-! Move a Euclidean clearance at the selected signed period to a lattice separation at the combined depth. Both query and endpoint rounding errors are paid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Tile

open Critical Network MeasureTheory Filter Set
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Recovery.Local.Grid (tile point mem_tile)
open Stress.Fixed.Construction.Mesh.Root (embed nearest)
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (scene Ready)
open Contact (Words)
open Survey (Index)
open Real (exp)
open scoped Topology Classical symmDiff

variable {κ : Type} {F : Flow.Frame κ} {b : Book κ} {t : F.Tone} {u : Words t}
    {j : ℕ} {a v R r δ ε σ : ℝ} {x y z : Point 2} {i c : Site}

variable {v : ℤ} {A : ℝ}

theorem shifted (ha : 0 < a) (hx : x ∈ piece a z i)
    (hy : dist (point a c) (y-z) ≤ a)
    (hd : 2*a ≤ r) (hA : 1 ≤ A)
    (h : 4*A*r ≤ QFTInfra.Foundation.radius (x-y)) :
    A*r ≤ a*‖i-c‖ := by
  have ht := (abs_le.mp (discrepancy ha hx hy)).2
  have hh := h.trans (Collision.Ring.radius_le_two_norm _)
  have hr := le_mul_of_one_le_left ((mul_pos two_pos ha).le.trans hd) hA
  linarith only [ht,hh,hr,hd]

local notation "a₀" => Subtype.val (Signal.step F j)

theorem shift_period (hx : x ∈ piece a₀ z i)
    (hy : dist (point a₀ c) (y-z) ≤ a₀)
    (hd : 2*a₀ ≤ F.period^v) (hA : 1 ≤ A)
    (h : 4*A*F.period^v ≤ QFTInfra.Foundation.radius (x-y)) :
    A*F.period^(v+(j:ℤ)) ≤ ‖i-c‖ := by
  rw [zpow_add₀ F.period_pos.ne',zpow_natCast,← mul_assoc,mul_comm _ (F.period^j)]
  exact (le_inv_mul_iff₀ (pow_pos F.period_pos j)).mp
    (shifted (Signal.step F j).property hx hy hd hA h)

local notation "p₀" => Contact.marks b t j u

theorem magnetic_distance (hu : Ready ε t j u) (k : Index p₀)
    (hd : 2*a₀ ≤ F.period^v) (hA : 1 ≤ A)
    (h : 4*A*F.period^v ≤ QFTInfra.Foundation.radius
      (x-center u (Target.numbering b j u k))) :
    A*F.period^(v+(j:ℤ)) ≤ ‖address a₀ (origin t) x - ((p₀).get k).1‖ := by
  rw [Target.at_index hu k]
  exact shift_period (mem_piece.mpr rfl) (Collision.rounded_dist (Signal.step F j)
    (Signal.place F.ratio.val (scene t) (Target.atom u k))) hd hA h

theorem reference_distance (hu : Ready ε t j u) (k : Index p₀)
    (hd : 2*a₀ ≤ F.period^v) (hA : 1 ≤ A)
    (h₀ : 4*A*F.period^v ≤ QFTInfra.Foundation.radius x)
    (h₁ : 4*A*F.period^v ≤ QFTInfra.Foundation.radius
      (x-axis (scale b u (Target.numbering b j u k)))) :
    A*F.period^(v+(j:ℤ)) ≤ ‖address a₀ 0 x‖ ∧
    A*F.period^(v+(j:ℤ)) ≤ ‖address a₀ 0 x - Survey.axis ((p₀).get k).2.1‖ := by
  have ha := (Signal.step F j).property
  have hx : x ∈ piece a₀ 0 (address a₀ 0 x) := mem_piece.mpr rfl
  constructor
  · have he := shift_period hx (c := 0) (y := 0) (by
      rw [point,map_zero,smul_zero,sub_zero,dist_self]
      exact ha.le) hd hA (by rwa [sub_zero])
    rwa [sub_zero] at he
  rw [Target.at_index hu k]
  exact shift_period hx (axis_error ha (length_error ha
    (scale_pos b u (Target.numbering b j u k)).le)) hd hA h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Tile
end
