module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Site

/-! Split a true parent word into the observed coordinates and the unused complement. Padding chooses just one representative of each observed word. -/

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

def split (h : I ⊆ A) (C : Type) : Words C A ≃ Words C I × Words C (A \ I) where
  toFun a := (Roster.pull h a,Roster.pull sdiff_subset a)
  invFun y i := if e : i.val ∈ I then y.1 ⟨_,e⟩ else y.2 ⟨_,mem_sdiff.mpr ⟨i.property,e⟩⟩
  left_inv a := by
    funext i
    dsimp only
    split <;> rfl
  right_inv y := by
    apply Prod.ext
    · funext i
      exact dite_eq_left i.property
    funext i
    exact dite_eq_right (mem_sdiff.mp i.property).2

def padded (I : Finset Site) (pad : C) (a : Words C A) : Prop :=
  Roster.pull (sdiff_subset : A \ I ⊆ A) a = fun _ => pad

theorem padded_iff (I : Finset Site) (pad : C) (a : Words C A) :
    padded I pad a ↔ ∀ i, (i : ↥A).val ∉ I → a i = pad := by
  refine ⟨fun h i hi => congrFun h ⟨_,mem_sdiff.mpr ⟨i.property,hi⟩⟩,?_⟩
  exact fun h => funext fun i => h ⟨i.val,(mem_sdiff.mp i.property).1⟩ (mem_sdiff.mp i.property).2

theorem in_part (h : I ⊆ A) (a : Words C I) (b : Words C (A \ I)) :
    Roster.pull h ((split h C).symm (a,b)) = a :=
  congrArg Prod.fst ((split h C).apply_symm_apply (a,b))

theorem out_part (h : I ⊆ A) (a : Words C I) (b : Words C (A \ I)) :
    Roster.pull (sdiff_subset : A \ I ⊆ A) ((split h C).symm (a,b)) = b :=
  congrArg Prod.snd ((split h C).apply_symm_apply (a,b))

theorem spare {D : Finset Site} (hd : D ⊆ A) :
    Disjoint (A \ I) D ↔ D ⊆ I := by
  constructor
  · intro h z hz
    by_contra hn
    exact disjoint_left.mp h (mem_sdiff.mpr ⟨hd hz,hn⟩) hz
  exact fun h => disjoint_left.mpr fun z hz hi => (mem_sdiff.mp hz).2 (h hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
