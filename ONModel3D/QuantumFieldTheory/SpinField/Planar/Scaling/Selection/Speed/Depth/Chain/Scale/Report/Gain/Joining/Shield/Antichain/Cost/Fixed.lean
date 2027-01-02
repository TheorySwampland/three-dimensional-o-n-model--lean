module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.Unchanged
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Scalar

/-! Changing a free stopped letter leaves every central transition weight fixed. This property applies to the exact selected correction and to its reference row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join

open Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width index)
open Recovery.Layer.Band.Tree (child offset)
open Translation.Placement (ancestor)
open Precision.Circuit.Roster (coreSites)
open Letter.Period.Magnetic.Packing (Grid)
open scoped Classical
attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {m i j N : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index} {x y : Site} {U V : Finset Site} {J : Finset (Grid m)}
    (hr : ∀ j y, L.Regular j y)
    (ha : (A : Set L.Index).Pairwise fun i j => Disjoint (below L i) (below L j))

set_option maxHeartbeats 800000

open Precision.Circuit.Roster (Core coreSites)
variable {H : ℝ} {D : Finset Site}
local notation "W₀" => (width m : ℝ)

open Acceleration.Register (Packet size)
open Turn.Draw (Marked)
variable {p : Marked} {Y I : Finset Site} {v : Finset (Finset Site)}
  {r u δ : ℝ}

open Precision.Circuit.Board (vacant)
open Precision.Circuit.Regroup (options)
open Precision.Circuit.Transmit (target)
open Precision.Circuit.Prune (place)
open Precision.Circuit.Roster (Words)
variable {M X : Finset Site} (w : ↥(options m (X \ M) p))

local notation "Z₀" => place J (held A j U) I p w

open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Calibration.Parent (Central address)
open Precision.Circuit.Roster (pay get_mem)
variable {B : Type} [Fintype B] (pad : B)
    (P : Site → Word B m → Law B) (K : Word B m → Law B)

theorem constant_pay {D : Finset Site} (a : Words B D) {x y : Words B V}
    (he : ∀ i : ↥V, i.val ∈ coreSites J I → x i = y i)
    (hV : coreSites J I ⊆ V) {z : Site} (hz : z ∈ I) (hc : Central J (P z)) :
    pay pad P a x z = pay pad P a y z := by
  have ht : P z (Precision.Circuit.Roster.word pad x m z) =
      P z (Precision.Circuit.Roster.word pad y m z) := by
    refine hc _ _ fun d hd => ?_
    have h : address z d ∈ coreSites J I :=
      mem_biUnion.mpr ⟨z,hz,mem_image_of_mem _ hd⟩
    unfold Precision.Circuit.Roster.word
    rw [get_mem pad x (hV h),get_mem pad y (hV h)]
    exact he _ h
  rw [pay,pay,ht]

include hr ha in
theorem constant_scalar (hI : I ⊆ required J A (j+1))
    (hP : ∀ z ∈ I, Central J (P z)) (hK : Central J K)
    (d : Finset Site → ℝ) (a : Words B (target m M p))
    {x y : Words B Z₀}
    (he : ∀ i : ↥Z₀, i.val ∉ free (sites A j) U w.val → x i = y i) :
    Precision.Circuit.Prune.scalar w pad P K d J x a =
      Precision.Circuit.Prune.scalar w pad P K d J y a := by
  have hs : coreSites J I ⊆ Z₀ := subset_union_right.trans subset_union_right
  have hxy (i : ↥Z₀) (hi : i.val ∈ coreSites J I) : x i = y i :=
    he _ (fun h => disjoint_left.mp (stops_separate hr ha hI) (mem_sdiff.mp h).1 hi)
  unfold Precision.Circuit.Prune.scalar
  split
  · refine congrArg₂ (· * ·) rfl (prod_congr rfl fun z hz => ?_)
    rw [constant_pay pad P a hxy hs hz (hP z hz),constant_pay pad (fun _ => K) a hxy hs hz hK]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join
end
