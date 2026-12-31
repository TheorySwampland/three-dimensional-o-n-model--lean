module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Hit.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Canonical

/-! The tape and the full angular model need only have the same law
on the disclosed record and the tested cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Hit

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : X → Y} {d f : Y → Y} {P : Kernel Y Y} [IsMarkovKernel P]

theorem posterior [MeasurableEq Y] (hd : Measurable d) (hf : Measurable f)
    (hdd : ∀ y, d (d y) = d y) (hp : P ∘ₘ ν = ν) (hs : ∀ y, ∀ᵐ z ∂P y, d z = d y) (hr : ∀ y, P (d y) = P y) :
    ν.map (fun y => (d y,f y)) = ν.map d ⊗ₘ P.map f := by
  have : IsProbabilityMeasure (ν.map d) :=
    (Measure.isProbabilityMeasure_map_iff hd.aemeasurable).mpr inferInstance
  refine fiber hd hf ?_ ?_
  · refine Eq.trans ?_ hp
    refine Measure.ext fun s h => ?_
    rw [Measure.bind_apply h P.aemeasurable,Measure.bind_apply h P.aemeasurable,
      lintegral_map (P.measurable_coe h) hd]
    exact lintegral_congr fun y => congrArg (fun m : Measure Y => m s) (hr y)
  have ht : ∀ᵐ y ∂ν.map d, d y = y :=
    (ae_map_iff hd.aemeasurable (measurableSet_eq_fun hd measurable_id)).mpr
      (.of_forall hdd)
  filter_upwards [ht] with y hy
  exact (hs y).mono fun _ hz => hz.trans hy

variable {a : Y → Y} {Z : Type} [MeasurableSpace Z]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem smaller (hg : Measurable g) (ha : Measurable a)
    (he : μ.map (a ∘ g) = ν.map a) {b : Y → Z} (hb : Measurable b)
    (hd : ∀ y, b (a y) = b y) : μ.map (b ∘ g) = ν.map b := by
  have ht : b ∘ a = b := funext hd
  have h := congrArg (fun m : Measure Y => m.map b) he
  rw [Measure.map_map hb (ha.comp hg),Measure.map_map hb ha,← Function.comp_assoc,ht] at h
  exact h

variable [StandardBorelSpace X] [Nonempty X] [MeasurableEq Y]
    [MeasurableSpace.CountableOrCountablyGenerated Y Y] {K : Kernel X X} [IsMarkovKernel K]

theorem project (hg : Measurable g) (ha : Measurable a)
    (he : μ.map (a ∘ g) = ν.map a) (hd : Measurable d) (hf : Measurable f)
    (hd' : ∀ y, d (a y) = d y) (hf' : ∀ y, f (a y) = f y)
    (hdd : ∀ y, d (d y) = d y) (hp : P ∘ₘ ν = ν) (hs : ∀ y, ∀ᵐ z ∂P y, d z = d y) (hr : ∀ y, P (d y) = P y)
    (hk : K ∘ₘ μ = μ) (ht : ∀ x, ∀ᵐ z ∂K x, d (g z) = d (g x)) :
    P.map f =ᵐ[ν.map d] (K ∘ₖ condDistrib id (d ∘ g) μ).map (f ∘ g) := by
  have hu := smaller hg ha he hd hd'
  have hv := smaller hg ha he (hd.prodMk hf) (fun y => Prod.ext (hd' y) (hf' y))
  refine Kernel.ae_eq_of_compProd_eq ?_
  rw [← posterior hd hf hdd hp hs hr,← hu,← updated (hd.comp hg) (hf.comp hg) hk ht]
  exact hv.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Hit
end
