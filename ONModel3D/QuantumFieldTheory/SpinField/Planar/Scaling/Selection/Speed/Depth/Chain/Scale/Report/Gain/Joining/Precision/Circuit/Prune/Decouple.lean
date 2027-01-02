module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Slice

/-! A change in untouched stopped letters affects neither a selected parent row nor its signed correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune

open Finset Acceleration Calibration Turn
open Register (Packet)
open Cluster (site)
open Translation.Packet (packets mem_packets)
open Board (available vacant touches rests)
open Roster (Words retained coreSites)
open Raise (Touched Record)
open Letter.Period.Magnetic.Packing (Grid)
open Regroup (options mem_options discarded)
open Draw (Marked)
open Transmit (target Scope)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open scoped Classical

variable {C : Type} {H : ℝ} {m : ℕ} {J : Finset (Grid m)}
    {U B A Z M X Y I V : Finset Site} {p : Marked} {D : Finset (Finset Site)}
    (s : Scope m U A B Z M) (hp : p.1 ∈ packets H (available H U B))
    (v : ↥(options m (A \ M) p)) (hI : I ⊆ target m M p)

local notation "R₀" => retained J Z p v
local notation "M₀" => target m M p
local notation "D₀" => discarded m p v.val
set_option maxHeartbeats 1100000
local notation "X₀" => place J Z I p v
open Network Network.Flow
open Letter.Period.Magnetic
open Slot (Mass Room)
open Support (Space)
open Parent (Length Entries)
open Initial.Place (Invariant)
open Exterior (Reading Separation)
variable {κ : Type} {F : Frame κ} {n : ℕ} {u r δ : ℝ} {o : F.Tables}
    (g : Cluster.Scheme F u r H δ m n) (l : Length F u r δ)
    (prior : Words C B → Space F (r*(1/2+δ)) r B)
    (d d' : Entries C F (r*(1/2+δ)) r) (W : C → Mass F u)
    [Fintype C] (pad : C) (P : Site → Word C m → Law C) (K : Word C m → Law C)
local notation "v₀" => r*(1/2+δ)
variable (η : Wide) (w : Finset Site → ℝ)
local notation "D₁" => Arrival.active (And.right (mem_packets.mp hp)) v
local notation "U₀" => Board.vacant (place J Z I p v) B (Subtype.val v)
variable {T R : Finset Site}
    (h : Division (Board.vacant (place J Z I p v) B v.val) T R)
    (z : Words C B) (y : Touched C (Arrival.active (mem_packets.mp hp).2 v))
    (c : Words C T) (e : Words C R)
local notation "X₁" => slice s hp v pad h z y c e
local notation "L₀" => (fun _ : Site => K)
local notation "X₂" => slice s hp v pad h z y c (fun _ => pad)
variable (hf : Disjoint (coreSites J I) R)
    (hP : ∀ i ∈ I, Parent.Central J (P i)) (hK : Parent.Central J K)

omit [Fintype C] in
theorem slice_else (i : ↥X₀) (hi : i.val ∉ R) :
    X₁ i = X₂ i := by
  by_cases hb : i.val ∈ B
  · exact congrFun ((slice_old s hp v pad h z y c e).trans
      (slice_old s hp v pad h z y c (fun _ => pad)).symm) ⟨i.val,hb⟩
  by_cases hv : i.val ∈ Register.support v.val
  · obtain ⟨Y,hY,hi⟩ := Register.mem_support.mp hv
    obtain ⟨j,hj⟩ := (D₁).enumerate.surjective ⟨Y,hY⟩
    have ht : i.val ∈ site D₁ j := by rw [site,hj]; exact hi
    exact congrFun (congrFun ((slice_touched s hp v pad h z y c e).trans
      (slice_touched s hp v pad h z y c (fun _ => pad)).symm) j) ⟨i.val,ht⟩
  have hu : i.val ∈ U₀ := mem_sdiff.mpr ⟨i.property,fun he => (mem_union.mp he).elim hb hv⟩
  rw [h.union] at hu
  have ht := (mem_union.mp hu).resolve_right hi
  exact (slice_fixed s hp v pad h z y c e ⟨i.val,ht⟩).trans
    (slice_fixed s hp v pad h z y c (fun _ => pad) ⟨i.val,ht⟩).symm

include hf hP hK in
theorem independent (a : Words C M₀) :
    scalar v pad P K w J X₁ a = scalar v pad P K w J X₂ a := by
  have hi : coreSites J I ⊆ X₀ := subset_union_right.trans subset_union_right
  have he : Roster.pull hi X₁ = Roster.pull hi X₂ :=
    funext fun i => slice_else s hp v pad h z y c e ⟨i.val,hi i.property⟩
      (fun hr => disjoint_left.mp hf i.property hr)
  unfold scalar
  split
  · refine congrArg ((∏ S ∈ p.1, w S)⁻¹ * ·) (prod_congr rfl fun i hI => ?_)
    rw [Roster.pay_sub pad P a X₁ hi (Subset.refl _) hI (hP i hI),
      Roster.pay_sub pad L₀ a X₁ hi (Subset.refl _) hI hK,
      Roster.pay_sub pad P a X₂ hi (Subset.refl _) hI (hP i hI),
      Roster.pay_sub pad L₀ a X₂ hi (Subset.refl _) hI hK,he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
