module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Slots

/-! Retain separate linear tests for each inherited, active and ordinary slot, including every unmodified letter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune

open Finset Network Network.Flow Acceleration Calibration
open Letter.Period.Magnetic
open Initial (Tested)
open Initial.Place (act)
open Function (update update_self update_of_ne update_eq_self)
open Support (Space Fiber)
open Slot (Mass)
open Mark.Tree (nodes)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Circuit.Action (Uses Port moved)
open scoped Classical

variable {κ ι : Type} {F : Frame κ} {u v r H δ : ℝ} {m n : ℕ} {B X Y : Finset Site}
    (g : Cluster.Scheme F u r H δ m n) (l : Parent.Length F u r δ) (η : Wide)

local notation "v₀" => r*(1/2+δ)
set_option maxHeartbeats 1300000
open Translation.Packet (packets mem_packets)
open Board (available)
open Register (Packet)
open Cluster (site)

variable {D : ι → Route} {E : Finset (Finset Site)}
    (he : Packet H E) {V : Finset Site}
variable [Fintype ι] [DecidableEq ι]
    {a : Input F u (r*(1/2+δ)) r D → Space F (r*(1/2+δ)) r B}

local notation "S₁" => Input F u (r*(1/2+δ)) r (rows D he V)
local notation "S₂" => Sample F u (r*(1/2+δ)) r (rows D he V)
local notation "N₁" => (fun i => Atom F u (r*(1/2+δ)) r (rows D he V i))

def incoming (x : S₁) :=
  (Raise.occupied g he).product η g.protect (g.room.trans_lt g.small)
    (fun i => x (.inr (.inl i)))

def background (x : S₁) :=
  (Raise.ordinary g l.small l.lattice V).product η g.protect g.small
    (fun i => Support.toSingle r (x (.inr (.inr (V.equivFin.symm i)))))

omit [Fintype ι] in
theorem uses_incoming :
    Uses (groups ι E V) (incoming (D := D) g η he) := by
  let t (i : Fin E.card) : Slots ι E V := .inr (.inl i)
  have ht : Function.Injective t := fun _ _ h => Sum.inl.inj (Sum.inr.inj h)
  exact Action.singleton (P := (N₁)) t ht (p := fun i x => x (t i))
    (fun i => Uses.slot (t i)) ((Raise.occupied g he).product η g.protect (g.room.trans_lt g.small))
    (fun _ => Turn.tested_slot _ _ _ _)

omit [Fintype ι] in
theorem uses_background :
    Uses (letters ι E V) (background (D := D) g l η he) := by
  let t (i : Fin V.card) : Slots ι E V := .inr (.inr (V.equivFin.symm i))
  have ht : Function.Injective t := fun _ _ h => V.equivFin.symm.injective
    (Sum.inr.inj (Sum.inr.inj h))
  have heq : univ.image t = letters ι E V := by
    ext j
    simp only [letters,t,mem_image,mem_univ,true_and]
    exact ⟨fun ⟨i,h⟩ => ⟨V.equivFin.symm i,h⟩,
      fun ⟨i,h⟩ => ⟨V.equivFin i,by rw [V.equivFin.symm_apply_apply,h]⟩⟩
  rw [← heq]
  refine Action.singleton (P := (N₁)) t ht (E := fun _ => Fiber F u r {0})
    (p := fun i z => Support.toSingle r (z (t i))) ?_
    ((Raise.ordinary g l.small l.lattice V).product η g.protect g.small)
    (fun _ => Turn.tested_slot _ _ _ _)
  exact fun i => (Uses.slot (P := (N₁)) (t i)).move (Support.toSingle r)
    (fun _ => Turn.tested_reindex _ _)

theorem inherited (ha : Uses univ a) :
    Uses (oldSlots (ι := ι) E V) (fun x : S₁ => a (fun i => x (.inl i))) := by
  constructor
  · intro x y h
    exact ha.only _ _ fun i _ => h _ (mem_image_of_mem _ (mem_univ i))
  intro x i hi T hT
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  let z : Input F u (v₀) r D := fun i => x (.inl i)
  obtain ⟨L,hL⟩ := ha.test z j (mem_univ _) T hT
  refine ⟨L,fun y => ?_⟩
  refine Eq.trans ?_ (hL y)
  refine congrArg T (congrArg a (funext fun k => ?_))
  by_cases h : k = j
  · subst k; erw [update_self,update_self]
  erw [update_of_ne h,update_of_ne (show Sum.inl k ≠ (Sum.inl j : Slots ι E V) from
    fun e => h (Sum.inl.inj e))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
