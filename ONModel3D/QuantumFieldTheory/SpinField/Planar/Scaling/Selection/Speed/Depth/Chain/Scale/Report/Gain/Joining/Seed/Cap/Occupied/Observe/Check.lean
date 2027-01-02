module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Borel.Raw.Slice

/-! Check the mutual clearance of a middle graph and one exterior on their finite coordinate slices. Both graphs vary measurably. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe

open Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed (Graph)
open Spherical.Mixed.Borel (Slice)
open Spherical.Mixed.Borel.Raw (row row_borel recover)
open Spherical.Projection.Registration (Model)
open QFTInfra.Foundation (Point)
open Lens (View Away)
open Belt (Loose reach site)
open scoped Classical

variable {κ X : Type} [MeasurableSpace X] {F : Frame κ} {c : Point 2} {r U D : ℝ}
    {v : View F c r} {J g : X → Graph} {b : Bool}

theorem by_size {P : Graph → X → Prop} (hg : Measurable g)
    (h : ∀ n, MeasurableSet {x | P (Graph.assemble n (row n (g x))) x}) :
    MeasurableSet {x | P (g x) x} := by
  have he : {x | P (g x) x} = ⋃ n, {x | (g x).word.1 = n} ∩
      {x | P (Graph.assemble n (row n (g x))) x} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff]
    constructor
    · intro hx
      exact ⟨_,rfl,by rw [recover]; exact hx⟩
    rintro ⟨n,rfl,hx⟩
    rwa [recover] at hx
  rw [he]
  refine .iUnion fun n => MeasurableSet.inter ?_ (h n)
  exact measurableSet_eq_fun (measurable_length.comp (Graph.measurable_word.comp hg))
    measurable_const

theorem check_slice (v : View F c r) (D U : ℝ) (b : Bool)
    {n m : ℕ} {x : X → Slice n} {y : X → Slice m} (hx : Measurable x) (hy : Measurable y) :
    MeasurableSet {t | Loose v D U b (Graph.assemble n (x t)) (Graph.assemble m (y t))} := by
  change MeasurableSet {t | ∀ (i : Fin n) (j : Fin m),
    D*(Graph.assemble n (x t)).finalScale F.ratio.val i + Belt.reach v U (Graph.assemble m (y t)) j <
      dist ((Graph.assemble n (x t)).point i) (site v b (Graph.assemble m (y t)) j)}
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j => ?_
  have he : Measurable fun t => ((Graph.assemble m (y t)).place v.axis).2 j :=
    Mixed.measurable_item ((measurable_pi_apply j).comp (measurable_subtypeVal.comp hy.snd))
      measurable_const ((measurable_pi_apply j).comp hy.fst)
  have hr : Measurable fun t => Belt.reach v U (Graph.assemble m (y t)) j :=
    (((Item.measurable_last F.ratio.val).comp he).const_mul (U*F.period)).const_mul v.scale.val
  have hs : Measurable fun t => site v b (Graph.assemble m (y t)) j :=
    (Atlas.chart_continuous (Lens.pole b)).measurable.comp
      (((measurable_const (a := v.scale.val)).smul (Item.measurable_center.comp he)).add_const
        v.shift)
  exact measurableSet_lt ((((Graph.measurable_final F.ratio.val i).comp hx).const_mul D).add hr)
    (((Graph.measurable_point i).comp hx).dist hs)

theorem check (v : View F c r) (D U : ℝ) (b : Bool)
    (hJ : Measurable J) (hg : Measurable g) :
    MeasurableSet {t | Loose v D U b (J t) (g t)} := by
  refine by_size (P := fun j t => Loose v D U b j (g t)) hJ fun n => ?_
  refine by_size (P := fun a t => Loose v D U b (Graph.assemble n (row n (J t))) a) hg fun m => ?_
  exact check_slice v D U b ((row_borel n).comp hJ) ((row_borel m).comp hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe
end
