module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect.Tiny

/-! Passing to an arbitrarily small common period unit commutes with the magnetic jet after restoring the leg lengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short (units locations)
open Letter.Period.Separated (residue residue_project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open MvPowerSeries Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} {u : Short.Free.Fields a α}
    {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {η : Wide}

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "X" => (Fin r → ℝ)
local notation "β" => (width m:ℝ)

namespace Survey

variable (y : Survey u o η) (M : ℕ)

local notation "π₀" => Letter.Period.Separated.project a.drift M
local notation "τ" => Mark.Trace.jet a.drift M
local notation "J" => Letter.Period.Separated.Quotient a.drift M

open Joint.Detect (tiny tiny_legal lattice)
open Short.Free (Fields functional_word)
open Selection.Return.Local.Smooth (kernel)
open Short (region tags)

theorem transfer (w : Family) (d : Spacing) (hw : Function.Injective (locations w)) :
    Mark.moment (u.jet M) w =
      Germ.sample a.drift M (y.adjust w d) * Mark.moment (u.jet M) (tiny w d) := by
  let W := Short.Spin.label u.spectrum u.seed
  have hv (z : Family) (hz : Function.Injective (locations z)) :
      Mark.moment (u.jet M) z = π₀ (units (u.charge M) z) *
        (π₀ (u.norm M)^z.1 * π₀ (kernel a M (tags W z) (region (locations z)))) := by
    rw [Fields.jet,Fields.read,functional_word,Short.Free.value,ite_eq_left hz,Short.moment,map_mul]
    exact mul_left_comm (π₀ (u.norm M)^z.1) (π₀ (units (u.charge M) z)) _
  have he : π₀ (units (u.charge M) w) = Germ.sample a.drift M (y.adjust w d) *
      π₀ (units (u.charge M) (tiny w d)) := by
    rw [y.adjust_sample,units,units,map_prod,map_prod]
    change _ = _ * (∏ _ : Fin w.1, π₀ (u.charge M d.val))
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    change π₀ (u.charge M (w.2 i).first) =
      π₀ (u.charge M ((w.2 i).first / d.val)) * π₀ (u.charge M d.val)
    rw [← map_mul,← u.charge_mul M _ (div_pos (w.2 i).first_pos d.property) _ d.property,
      div_mul_cancel₀ _ d.property.ne']
  rw [hv _ hw,hv _ (show Function.Injective (locations (tiny w d)) from hw),he]
  exact mul_assoc (Germ.sample a.drift M (y.adjust w d)) (π₀ (units (u.charge M) (tiny w d)))
    (π₀ (u.norm M)^w.1 * π₀ (kernel a M (tags W w) (region (locations w))))

theorem plain (w : Family) (hw : Legal F.protect F.ratio.val w.2)
    (ht : F.Tuned w) (hp : Plain w) :
    Germ.sample a.drift M (Mark.datum o η y.x w) = Mark.moment (u.jet M) w := by
  change (τ).diagram o η y.x w = _
  rw [y.book.state_eq _ _ (y.trace M) hw ht,y.book.plain _ _ y.fit hw hp]
  rfl

end Survey

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
