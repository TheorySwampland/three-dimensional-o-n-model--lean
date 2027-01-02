module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.ChildFrame

/-! A stationary channel compares a parent letter with the conditional sum of the children on any fixed exterior. The table is first put back in the affine frame at the actual point of the arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Kernel

open Finset Network Network.Flow Filter
open Slot (Mass scale)
open Scaling.Selection.Letter.Period.Magnetic
open Scaling.Selection.Letter.Period.Magnetic.Recovery
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Acceleration.Support (Space toSlot)
open Precision.Chart
open scoped Classical Topology

variable {κ A Θ : Type} [Fintype A] [Fintype Θ]
    {F : Frame κ} {u Δ σ : ℝ} {m : ℕ}
    (ℓ : ℕ) (S : Report.Step F u Δ σ m A Θ)
    {K : Reference.Channel (width m) A}
    (hi : Meet.Mixing.Interior K)
    (Y : A → Mass F u)
    {o : F.Tables} {x : Table.Map F.Tone}
    (hv : (scale F ℓ).val/2 < 1/2)
    {W : Flow.Family} (hW : Exterior F ((scale F ℓ).val/2) W)

local notation "r" => Subtype.val (scale F ℓ)

set_option maxHeartbeats 1050000

def difference (c : A) : Space F (r/2) r {0} :=
  Precision.Seed.Shrink.push ℓ S.region.small S.protect S.η (Y c) -
    Precision.Lift.push (Meet.Terminal.rule hi 0)
      (Child.word ℓ S.grading S.region.small S.protect S.η Y) c

theorem slot_replace (hp : 1 ≤ F.protect) (hu : u < 1/2) (θ : Wide) (O : Flow.Family)
    (o : F.Tables) (x : Table.Map F.Tone) (M : Mass F u) :
    Slot.pairing hp hu θ O o x M =
      Slot.pairing hp hu θ O (F.put o θ.width x) (F.slice (F.put o θ.width x) θ.width) M := by
  have ha : Initial.Tested (Slot.pairing hp hu θ O o x) := ⟨_,fun _ => rfl⟩
  have hb : Initial.Tested
      (Slot.pairing hp hu θ O (F.put o θ.width x) (F.slice (F.put o θ.width x) θ.width)) :=
    ⟨_,fun _ => rfl⟩
  refine congrFun (ha.ext_point θ hb ?_) M
  intro p
  rw [Slot.pairing_point,Slot.pairing_point,F.put_slice]

include hW in
theorem difference_slot (hk : S.weights.Realizes K S.mark S.r)
    (hY : ∑ a, Y a = Report.vacuum F u S.η)
    (hI : Initial.Place.Invariant F
      (Flow.value F.cost F.period_pos (F.put o S.η.width x) S.η.width))
    (c : A)
    (hu : Slot.pairing S.protect S.region.small S.η (Child.back F ℓ W) o x
      (Full.update S K Y c) = Slot.pairing S.protect S.region.small S.η
      (Child.back F ℓ W) o x (Y c)) :
    Slot.pairing S.protect hv S.η W o x (toSlot r (difference ℓ S hi Y c)) = 0 := by
  rw [slot_replace]
  change Child.against ℓ S.protect S.η (F.put o S.η.width x) hv W
    (difference ℓ S hi Y c) = 0
  have hv' := Child.consistent ℓ S.protect S.η _ hI hv hW
  rw [difference,map_sub,Child.update ℓ S Y hi hk hY hv',
    Child.back_test ℓ S.region.small S.protect S.η _ hI hv hW,
    Child.back_test ℓ S.region.small S.protect S.η _ hI hv hW]
  rw [slot_replace,slot_replace S.protect S.region.small S.η _ o x (Y c)] at hu
  exact sub_eq_zero.mpr hu.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Kernel
end
