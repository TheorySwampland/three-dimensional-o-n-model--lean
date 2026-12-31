module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Independent

/-! Disjoint collections of microscopic letters are independent at fixed
spins. Propagate that independence through any full observed row. -/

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

local instance (priority := 2000) indexDecidableBase (L : Layout m) : DecidableEq L.Index :=
  fun x y => Classical.propDecidable (x = y)

variable {Z : Type} [Fintype Z] {z : Z → Site}
    {t : Balance.Track B ρ J b G}

omit [MeasurableSpace B] [MeasurableSingletonClass B] [MeasurableSpace U]
    [MeasurableSingletonClass U] in
theorem independent_row {i : ℕ} {X : L.State B U → Z → B}
    {Y : L.State B U → Z → Word B m} {P : Z → Law (Word B m)}
    {K : Ordered L.Index (L.letter B U) (Pattern 2 L.region)} {H : Z → Word B m → Law B}
    {η : Pattern 2 L.region} (a : Growth.Row K i X (fun w j => H j (Y w j)))
    (h : Independent (K.law η) Y P) :
    Independent (K.law η) X (fun j => (P j).bind (H j)) := by
  intro g
  have ht := Growth.predict_row a η (fun _ x => ∏ j, g j (x j)) (fun _ _ _ => rfl)
  simp only [Law.array_factor] at ht
  refine ht.trans ((h (fun j y => (H j y).mean (g j))).trans ?_)
  exact prod_congr rfl fun j _ => (Law.bind_mean ..).symm

namespace Rows

variable (r : Rows L B) (t : Balance.Track B ρ J b G)

def start (H : Word B m → Law B) (η : Pattern 2 L.region) (z : Site) : Law (Word B m) :=
  if h : z ∈ L.leaf then Law.array (fun d => r.sensor ⟨z,h⟩ d η) else
    Law.array (fun _ => H Classical.ofNonempty)

theorem independent_input (η : Pattern 2 L.region) (hz : Function.Injective z)
    (hs : ∀ j, z j ∈ L.leaf) :
    Independent ((r.book t).law η) (fun x j => L.input x (z j)) (fun j => r.start ρ.kernel η (z j)) := by
  let P (q : Z × ↥(box m)) := r.sensor ⟨z q.1,hs q.1⟩ q.2 η
  let Y (x : L.State B U) (q : Z × ↥(box m)) := L.input x (z q.1) q.2
  suffices h : Independent ((r.book t).law η) Y P by
    simp only [start,dite_eq_left (hs _)]
    exact Independent.group (x := fun x j => L.input x (z j))
      (K := fun j d => r.sensor ⟨z j,hs j⟩ d η) h
  let K := r.book t
  let K' : Ordered L.Index (L.letter B U) Unit :=
    ⟨K.level,fun j _ => K.kernel j η,fun j _ => K.earlier j η⟩

  let I : (Z × ↥(box m)) ↪ L.Index :=
    ⟨fun q => .inl (⟨z q.1,hs q.1⟩,q.2),fun x y h => Prod.ext
      (hz (congrArg Subtype.val (congrArg Prod.fst (Sum.inl.inj h))))
      (congrArg (fun q : ↥L.leaf × ↥(box m) => q.2) (Sum.inl.inj h))⟩
  let a : Growth.Row K' 0 Y (fun _ => P) :=
    ⟨I,fun _ => rfl,fun _ x => x,fun x q => congrFun (L.input_eq x (hs q.1)) q.2,
      fun _ _ _ _ => rfl,fun _ _ _ => rfl⟩
  intro g
  have ht := Growth.predict_row a () (fun _ y => ∏ q, g q (y q)) (fun _ _ _ => rfl)
  rw [Law.mean_const] at ht
  exact ht.trans (Law.array_factor P g)

end Rows

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
