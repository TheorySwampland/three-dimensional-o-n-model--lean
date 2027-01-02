module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Gap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pay the complete change in the geometric and marked exponents from the common width selected before the trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow MeasureTheory Critical Spherical
open QFTInfra.Foundation (Point)
open Mark.Tree (nodes mem_nodes nodes_join)
open Letter.Period.Magnetic.Placement (Layout stack place inside_place)
open Mixed (Graph)
open Projection.Registration (Model)
open Lens (View Away)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {u b B d : ℝ} {c : Point 2}
    {w z : Network.Flow.Family} {M : Projection.Registration.Model F}
    {r U : ℝ} {v : View F c r}

open Spherical.Projection.Registration.Model (extent)

theorem count_le (G : Frame κ) (w : Network.Flow.Family) :
    (count w.2:ℝ) ≤ Slot.size G w := by
  have h : 0 ≤ gaps w.2 2 := Volume.nonneg ..
  unfold Slot.size
  exact le_trans (le_add_of_nonneg_left (by positivity : (0:ℝ) ≤ 1 + (w.1:ℝ)))
    (le_add_of_nonneg_right (mul_nonneg (gapRate_pos _).le h))

theorem size_le (he : F.ratio.val = G.ratio.val)
    (hx : ∀ i, QFTInfra.Foundation.radius (w.2 i).center ≤ 2) :
    extent F (chart w) 2 ≤ 32^3 * Slot.size G w + gapRate F.ratio.val * tail := by
  have hh := mul_le_mul_of_nonneg_left (gap_chart hx) (gapRate_pos F.ratio.val).le
  change 1+(w.1:ℝ)+count w.2+gapRate F.ratio.val*(chart w).gap 2 ≤ _
  unfold Slot.size
  rw [← he]
  linarith only [hh,Nat.cast_nonneg (α := ℝ) w.1,Nat.cast_nonneg (α := ℝ) (count w.2)]

theorem total_le {η θ : Wide} {ζ : ℝ} (hζ : 0 < ζ) (h : 32^3 * ζ + η.val ≤ θ.val)
    (he : F.ratio.val = G.ratio.val)
    (hx : ∀ i, QFTInfra.Foundation.radius (w.2 i).center ≤ 2) :
    ζ * extent F (chart w) 2 + (count w.2:ℝ) * η.val ≤
      ζ * (gapRate F.ratio.val * tail) + θ.val * Slot.size G w := by
  have hs := count_le G w
  have hn := (Nat.cast_nonneg (α := ℝ) (count w.2)).trans hs
  linarith only [mul_le_mul_of_nonneg_left (size_le he hx) hζ.le,
    mul_le_mul_of_nonneg_right h hn,mul_le_mul_of_nonneg_right hs η.nonneg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
