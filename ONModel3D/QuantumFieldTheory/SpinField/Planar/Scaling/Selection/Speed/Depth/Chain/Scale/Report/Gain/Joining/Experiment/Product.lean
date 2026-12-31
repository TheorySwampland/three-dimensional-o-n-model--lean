module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Rows

/-! At fixed spins the uncorrected microscopic input is a product over
all cells and their daughters. The later private transitions disappear. -/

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

namespace Rows

variable (r : Rows L B) (t : Balance.Track B ρ J b G)


local instance (priority := 2000) indexDecidable (L : Layout m) : DecidableEq L.Index :=
  fun x y => Classical.propDecidable (x = y)

theorem mean (f : (↥L.leaf → Word B m) → ℝ) (η : Pattern 2 L.region) :
    ((r.book t).law η).mean (fun x => f (L.leaf.restrict (L.input x))) =
      (Law.array (fun z => Law.array (fun d => r.sensor z d η))).mean f := by
  let P (j : ↥L.leaf × ↥(box m)) := r.sensor j.1 j.2 η
  let X (x : L.State B U) (j : ↥L.leaf × ↥(box m)) : B := x (.inl j)
  have he (x : L.State B U) : L.leaf.restrict (L.input x) = Function.curry (X x) :=
    funext fun z => L.input_eq x z.property
  simp only [he]
  have hm : ((r.book t).law η).mean (fun x => f (Function.curry (X x))) =
      (Law.array P).mean (fun y => f (Function.curry y)) := by
    let K := r.book t
    let K' : Ordered L.Index (L.letter B U) Unit :=
      ⟨K.level,fun j _ => K.kernel j η,fun j _ => K.earlier j η⟩
    let a : Growth.Row K' 0 X (fun _ => P) :=
      ⟨⟨Sum.inl,fun _ _ h => Sum.inl.inj h⟩,fun _ => rfl,fun _ x => x,fun _ _ => rfl,
        fun _ _ _ _ => rfl,fun _ _ _ => rfl⟩
    have ht := Growth.predict_row a () (fun _ y => f (Function.curry y)) (fun _ _ _ => rfl)
    rw [Law.mean_const] at ht
    exact ht
  rw [hm]
  refine Fintype.sum_equiv (Equiv.curry _ _ _) _ _ fun x => congrArg (· * f (Function.curry x)) ?_
  simp only [Law.array,Fintype.prod_prod_type]
  rfl

end Rows

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
