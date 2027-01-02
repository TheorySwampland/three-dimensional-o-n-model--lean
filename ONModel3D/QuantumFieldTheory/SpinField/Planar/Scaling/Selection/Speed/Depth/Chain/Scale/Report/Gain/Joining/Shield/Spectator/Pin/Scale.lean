module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin.Perimeter

/-! Compress the old graph without changing its order or its measured period. Separated pairs may be read in the opposite order at the original physical scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin

open MeasureTheory Network Network.Flow Critical Finset
open QFTInfra.Foundation (Point Config)
open Reference (Reader)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Recovery.Letter.Restart (wide)
open Scaling.Selection.Letter.Period.Magnetic.Placement (Layout shift)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Valid Invariant act)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Window (encoded)
open Mark.Tree (nodes nodes_join nodes_scale mem_nodes)
open Slot (Mass Local shrinkBy)
open Placed (Avoid ApartFrom Span Far)
open Precision
open scoped Classical
variable {κ : Type} {F : Frame κ} {u v s : ℝ} {ℓ N n : ℕ}
    {V : Finset Site} {L : Layout F u v n} {z w : Flow.Family}
    {θ : Wide} {o : F.Tables}
local notation "a₀" => Recovery.Letter.Bump.mesh N

theorem unit_wide (N : ℕ) : wide N * Recovery.Letter.Bump.mesh N = Frame.unit.2 :=
  Subtype.ext ((mul_comm ..).trans (shrink_wide N))

theorem wide_scale (N : ℕ) (w : Flow.Family) :
    shrinkBy (wide N) (shrinkBy (Recovery.Letter.Bump.mesh N) w) = w := by
  rw [Mark.scale_scale,unit_wide,Visit.unit_shrink]

theorem zero_act (t : Spacing) : act (0,t) = Item.scale t := by
  funext a
  rw [act]
  change Letter.Period.Magnetic.Placement.shift 0 (a.scale t) = _
  cases a.scale t <;> simp [Letter.Period.Magnetic.Placement.shift]

theorem valid_scale {t : Spacing} (ht : ∃ j : ℤ, t.val = F.period^j) (hw : Valid F w) :
    Valid F (shrinkBy t w) := by
  obtain ⟨j,hj⟩ := ht
  exact ⟨(legal_scale _ _).mpr hw.1,Slot.tuned_shrink _ hj hw.2⟩

theorem invert_period (hp : ∃ j : ℤ, (a₀).val = F.period^j) :
    ∃ j : ℤ, (wide N).val = F.period^j := by
  obtain ⟨j,hj⟩ := hp
  refine ⟨-j,?_⟩
  rw [zpow_neg,← hj]
  exact (inv_inv _).symm

theorem reverse_apart (t : Spacing) (h : ApartFrom F w z) :
    ApartFrom F (shrinkBy t z) (shrinkBy t w) := by
  intro i j
  change Apart F.protect F.ratio.val ((z.2 i).scale t) ((w.2 j).scale t)
  rw [Apart,Item.distance_scale,Item.last_scale,Item.last_scale,mul_left_comm F.protect,
    mul_left_comm F.protect,← mul_add,mul_lt_mul_iff_right₀ t.property,add_comm,radius_flip]
  exact h j i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin
end
