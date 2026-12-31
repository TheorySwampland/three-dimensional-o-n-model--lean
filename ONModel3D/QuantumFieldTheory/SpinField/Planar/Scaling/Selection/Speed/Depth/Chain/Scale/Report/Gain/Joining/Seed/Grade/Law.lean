module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Hit.Project

/-! Conditioning a randomized output on a disclosed record, on a
different sample space. An invariant update preserving that record
can be inserted just before drawing the output. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Grade

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r : X → Y} {d : Y → Y} {P : Kernel Y Y} [IsMarkovKernel P]
    {K : Kernel X X} [IsMarkovKernel K] {B : Kernel X Y} [IsMarkovKernel B]

omit [IsProbabilityMeasure ν] in
theorem law (hr : Measurable r) (B : Kernel X Y) [IsMarkovKernel B]
    {L : Kernel Y X} [IsMarkovKernel L]
    (hl : μ.map (fun x => (r x,x)) = μ.map r ⊗ₘ L) :
    (μ ⊗ₘ B).map (fun x => (r x.1,x.2)) = μ.map r ⊗ₘ (B ∘ₖ L) := by
  refine Measure.ext_prod fun {s t} hs ht => ?_
  rw [Measure.map_apply (show Measurable (fun q : X × Y => (r q.1,q.2)) from (hr.comp measurable_fst).prodMk measurable_snd) (hs.prod ht)]
  change (μ ⊗ₘ B) ((r ⁻¹' s) ×ˢ t) = _
  rw [Measure.compProd_apply_prod (hr hs) ht,Measure.compProd_apply_prod hs ht]
  let f (y : Y × X) := B y.2 t
  have hf : Measurable f := (B.measurable_coe ht).comp measurable_snd
  have he := Measure.setLIntegral_compProd (μ := μ.map r) (κ := L) hf hs MeasurableSet.univ
  rw [← hl,setLIntegral_map (hs.prod MeasurableSet.univ) hf (show Measurable (fun x => (r x,x)) from hr.prodMk measurable_id)] at he
  have hv : (fun x => (r x,x)) ⁻¹' (s ×ˢ Set.univ) = r ⁻¹' s := by ext; simp
  rw [hv] at he
  simp only [setLIntegral_univ,f] at he
  simp_rw [Kernel.comp_apply' _ _ _ ht]
  exact he

omit [IsProbabilityMeasure ν] in
theorem same_marginal {v : Y → Y} (hd : Measurable d) (hv : Measurable v)
    (hr : Measurable r)
    (h : ν.map (fun y => (d y,v y)) = (μ ⊗ₘ B).map (fun x => (r x.1,x.2))) :
    μ.map r = ν.map d := by
  have he := congrArg (fun m : Measure (Y × Y) => m.map Prod.fst) h
  rw [Measure.map_map measurable_fst (hd.prodMk hv),
    Measure.map_map measurable_fst (show Measurable (fun q : X × Y => (r q.1,q.2)) from (hr.comp measurable_fst).prodMk measurable_snd)] at he
  have ha : (μ ⊗ₘ B).map Prod.fst = μ := Measure.fst_compProd ..
  exact (congrArg (fun m : Measure X => m.map r) ha).symm.trans
    ((Measure.map_map hr measurable_fst).trans he.symm)

variable [StandardBorelSpace X] [Nonempty X] [MeasurableEq Y]
    [MeasurableSpace.CountableOrCountablyGenerated Y Y]

theorem conditional {v : Y → Y} (hd : Measurable d) (hv : Measurable v) (hr : Measurable r)
    (h : ν.map (fun y => (d y,v y)) = (μ ⊗ₘ B).map (fun x => (r x.1,x.2)))
    (hdd : ∀ y, d (d y) = d y) (hp : P ∘ₘ ν = ν) (hs : ∀ y, ∀ᵐ z ∂P y, d z = d y)
    (hx : ∀ y, P (d y) = P y) (hk : K ∘ₘ μ = μ) (ht : ∀ x, ∀ᵐ z ∂K x, r z = r x) :
    P.map v =ᵐ[ν.map d] B ∘ₖ (K ∘ₖ condDistrib id r μ) := by
  have hu := Hit.updated hr measurable_id hk ht
  rw [Kernel.map_id] at hu
  refine Kernel.ae_eq_of_compProd_eq ?_
  rw [← Hit.posterior hd hv hdd hp hs hx,h,← same_marginal hd hv hr h]
  exact law hr B hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Grade
end
