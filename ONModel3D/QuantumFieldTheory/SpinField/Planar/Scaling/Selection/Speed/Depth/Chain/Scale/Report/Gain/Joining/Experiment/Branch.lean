module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Base

/-! Disjoint daughter trees give independent outputs after all unpriced
rows, with the actual site-dependent composite laws at their roots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (child)
open Growth.Private (Volume)
open Joining.Shield.Frontier (Ordered)
open scoped Classical Topology

variable {B U : Type} [Fintype B] [Fintype U] {m i N : ℕ}

variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Layout m}

open StatisticalMechanics NonGaussian

local instance (priority := 2000) indexDecidableBranch (L : Layout m) : DecidableEq L.Index :=
  fun x y => Classical.propDecidable (x = y)

variable {Z : Type} [Fintype Z] {z : Z → Site}
    {t : Balance.Track B ρ J b G}

def Layout.Separate (L : Layout m) : Prop :=
  ∀ i z w, (i+1,z) ∈ L.nodes → (i+1,w) ∈ L.nodes → ∀ d e,
    L.down i z d = L.down i w e → z = w ∧ d = e

namespace Rows

variable (r : Rows L B) (t : Balance.Track B ρ J b G)

def output (H : Word B m → Law B) (η : Pattern 2 L.region) : ℕ → Site → Law B
  | 0, z => (r.start H η z).bind H
  | i+1, z => (Law.array (fun d => output H η i (L.down i z d))).bind (r.rule i z)

def node (hz : Function.Injective z) (hs : ∀ j, (i,z j) ∈ L.nodes) : Z ↪ L.Index where
  toFun j := .inr ⟨(i,z j),hs j⟩
  inj' _ _ h := hz (congrArg Prod.snd (congrArg Subtype.val (Sum.inr.inj h)))

theorem independent (η : Pattern 2 L.region) (hl : L.Separate)
    (hz : Function.Injective z) (hs : ∀ j, (i,z j) ∈ L.nodes) :
    Independent ((r.book t).law η) (fun x j => b (L.atom i x (z j)))
      (fun j => r.output ρ.kernel η i (z j)) := by
  induction i generalizing Z with
  | zero =>
    refine independent_row (i := 1) (H := fun _ => ρ.kernel)
      (Y := fun x j => L.input x (z j)) ?_
      (r.independent_input t η hz fun j => (L.base _).mp (hs j))
    exact ⟨node hz hs,fun _ => rfl,fun _ y => b y,
      fun x j => congrArg b (L.atom_eq x (hs j)),fun _ _ _ => t.channel _,
      fun _ _ he => by rw [input_eq he]⟩

  | succ i ih =>
    let v (p : Z × ↥(box m)) := L.down i (z p.1) p.2
    have hv : Function.Injective v := by
      intro x y he
      obtain ⟨he₁,he₂⟩ := hl i _ _ (hs x.1) (hs y.1) x.2 y.2 he
      exact Prod.ext (hz he₁) he₂
    have hu := ih hv (fun p => L.closed i (z p.1) (hs p.1) p.2)
    have hh := Independent.group (x := fun x j => L.word b i x (z j))
      (K := fun j d => r.output ρ.kernel η i (L.down i (z j) d)) hu
    refine independent_row (i := i+2) (H := fun j => r.rule i (z j)) ?_ hh
    refine ⟨node hz hs,fun _ => rfl,fun _ y => b y,
      fun x j => congrArg b (L.atom_eq x (hs j)),
      fun _ _ _ => History.retarget_mean t _ _,?_⟩
    intro x y he
    unfold Layout.word
    rw [atom_eq (i := i) he]

end Rows

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
