module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Pooled

/-! The numerical labels in a separated union come from the two actual pool embeddings. Active slots on opposite sides cannot collide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch

open Finset Network Network.Flow Network.Flow.Mark
open Letter.Period.Magnetic.Insertion.Tree (Branch Wall Template)
open Spherical Spherical.Mixed
open Spherical.Mixed.Magnetic (Carries Compatible allowed)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

variable {κ J ι : Type} [CommRing J] {z w u : Atlas.Space}
    {x : Branch (Space J) ι} {a : J} {h t : Space J}
    {L H P : Space J →ₗ[J] J}

open Speed.Depth.Radial.Magnetic.Word
open Network.Flow.Room (markSet)
open Letter.Period.Magnetic.Insertion.Tree.Route (packet hit physical sample mark_injective)
variable [Fintype κ] [Algebra ℝ J] (b : Book κ) (D : Module.End J (κ → J))
    (C : Matrix κ κ J) (L H : Space J →ₗ[J] J) (F : Frame κ)

    (w Y : Atlas.Space) (g : Graph) (f : ℕ → ι)
    (hf : Fit F) (hg : Legal F.protect F.ratio.val (g.place w).2)

local notation "σ" => form (kinds (g.place w))
local notation "p₀" => Tree.data (g.place w)
local notation "r₀" => Graph.initial g w

open Spherical.Projection.Registration (Model position)
open Spherical.Projection.Registration.Patch (pair Separated)
open Spherical.Projection.Registration.Patch.Cut (left right Packed OpenAt)
variable {w g} {G : Graph} {M : Model F}
local notation "U₀" => Spherical.Projection.Registration.Patch.union g G

open Letter.Period.Magnetic.Insertion.Tree (Reading)
open Network.Flow.Room (mem_markSet pair_mark mark_index)
local notation "f₁" => send id (left g G)
local notation "f₂" => send id (right g G)
local notation "p₁" => Spherical.Projection.Registration.Patch.pair g G
local notation "X₀" => output b D C L H F (U₀) w Y
local notation "X₁" => output b D C L H F g w Y
local notation "X₂" => output b D C L H F G w Y
set_option maxHeartbeats 1000000

open Spherical.Projection.Registration (pool_item)

theorem slots_address {A B : Family} (a : Fin A.1 → Fin B.1)
    (ha : ∀ i, B.2 (a i) = A.2 i) {i : ℕ} (hi : i ∈ markSet A) :
    send id a i ∈ markSet B := by
  have h := mark_index (mem_markSet.mp hi)
  let j : Fin A.1 := ⟨_,h⟩
  have he : Nat.pair j.val i.unpair.2 ∈ markSet A := (Nat.pair_unpair i).symm ▸ hi
  rw [mem_markSet,pair_mark] at he
  rw [send,dite_eq_left h,id_eq,mem_markSet,pair_mark,ha]
  exact he

theorem slots_injective {A : Family} {m : ℕ} (a : Fin A.1 → Fin m)
    (ha : Function.Injective a) : Set.InjOn (send id a) ↑(markSet A) := by
  intro i hi j hj h
  have hi' := mark_index (mem_markSet.mp hi)
  have hj' := mark_index (mem_markSet.mp hj)
  rw [send,send,dite_eq_left hi',dite_eq_left hj',id_eq,id_eq] at h
  have hu := congrArg Nat.unpair h
  rw [Nat.unpair_pair,Nat.unpair_pair,Prod.mk.injEq] at hu
  have hx := congrArg Fin.val (ha (Fin.ext hu.1))
  exact (Nat.pair_unpair i).symm.trans ((congrArg₂ Nat.pair hx hu.2).trans (Nat.pair_unpair j))

theorem slots_separate {A B : Family} {m : ℕ} (a : Fin A.1 → Fin m)
    (c : Fin B.1 → Fin m) (h : ∀ i j, a i ≠ c j)
    {i j : ℕ} (hi : i ∈ markSet A) (hj : j ∈ markSet B) :
    send id a i ≠ send id c j := by
  intro he
  rw [send,send,dite_eq_left (mark_index (mem_markSet.mp hi)),
    dite_eq_left (mark_index (mem_markSet.mp hj)),id_eq,id_eq] at he
  have hu := congrArg Nat.unpair he
  rw [Nat.unpair_pair,Nat.unpair_pair,Prod.mk.injEq] at hu
  exact h _ _ (Fin.ext hu.1)

theorem sends_left {n : ℕ} (hn : n ∈ markSet g.word) :
    f₁ n ∈ markSet (Graph.word (U₀)) :=
  slots_address (left g G) (pool_item (p₁) false) hn

theorem sends_right {n : ℕ} (hn : n ∈ markSet G.word) :
    f₂ n ∈ markSet (Graph.word (U₀)) :=
  slots_address (right g G) (pool_item (p₁) true) hn

theorem sends_injective : Set.InjOn (f₁) ↑(markSet g.word) := by
  refine slots_injective (left g G) (fun i j h => ?_)
  exact eq_of_heq (Sigma.mk.inj ((position (p₁)).injective h)).2

theorem sends_injective_right : Set.InjOn (f₂) ↑(markSet G.word) := by
  refine slots_injective (right g G) (fun i j h => ?_)
  exact eq_of_heq (Sigma.mk.inj ((position (p₁)).injective h)).2

theorem sends_apart {i j : ℕ} (hi : i ∈ markSet g.word) (hj : j ∈ markSet G.word) :
    f₁ i ≠ f₂ j := by
  refine slots_separate (left g G) (right g G) (fun _ _ h => ?_) hi hj
  exact Bool.false_ne_true (Sigma.mk.inj ((position (p₁)).injective h)).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch
end
