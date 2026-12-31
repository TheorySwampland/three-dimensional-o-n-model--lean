module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Hit.Project
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Split

/-! Represent each posterior test by a conditional average over actual
samples followed by an invariant update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Hit

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
open Shield.Frontier (Bounded Reads)
open Shield.Raw (Reading)
local notation "Check" => Stress.Fixed.Gap.Report.Test

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : X → Y} {d a : Y → Y} {V : Reading Y} {P : Kernel Y Y} [IsMarkovKernel P]
    {K : Kernel X X} [IsMarkovKernel K] {Z : X → ℝ} {B : ℝ}

structure Average (ν : Measure Y) (g : X → Y) (d : Y → Y) (V : Reading Y)
    (P : Kernel Y Y) (K : Kernel X X) (C : Kernel Y X) : Prop where
  fixed : ∀ᵐ y ∂ν, ∀ᵐ x ∂C y, d (g x) = d y
  exact_mean : ∀ᵐ y ∂ν, ∀ f, Bounded f → Reads V.view f →
    (∫ z, f z ∂P y) = ∫ x, (∫ q, f (g q) ∂K x) ∂C y

variable [StandardBorelSpace X] [Nonempty X] [MeasurableEq Y]
    [MeasurableSpace.CountableOrCountablyGenerated Y Y]

theorem average (hg : Measurable g) (ha : Measurable a)
    (he : μ.map (a ∘ g) = ν.map a) (hd : Measurable d)
    (hd' : ∀ y, d (a y) = d y) (hf' : ∀ y, V.view (a y) = V.view y)
    (hdd : ∀ y, d (d y) = d y) (hp : P ∘ₘ ν = ν) (hs : ∀ y, ∀ᵐ z ∂P y, d z = d y)
    (hr : ∀ y, P (d y) = P y) (hk : K ∘ₘ μ = μ) (ht : ∀ x, ∀ᵐ z ∂K x, d (g z) = d (g x))
    (hz : Check Z B) :
    ∃ C : Kernel Y X, IsMarkovKernel C ∧ Average ν g d V P K C ∧
      (∫ y, ∫ x, Z x ∂C y ∂ν) = ∫ x, Z x ∂μ := by
  let L := condDistrib id (d ∘ g) μ
  have hm := hd.comp hg
  have hu := smaller hg ha he hd hd'
  have hw := fixed μ hm
  rw [hu] at hw
  have hl := project hg ha he hd V.measurable hd' hf' hdd hp hs hr hk ht
  refine ⟨L.comap d hd,inferInstance,⟨ae_of_ae_map hd.aemeasurable hw,?_⟩,?_⟩
  · filter_upwards [ae_of_ae_map hd.aemeasurable hl] with y hy
    intro f hf hread
    change P.map V.view (d y) = (K ∘ₖ L).map (V.view ∘ g) (d y) at hy
    rw [Kernel.map_apply _ V.measurable,hr,Kernel.map_apply _ (V.measurable.comp hg)] at hy
    have ht : f ∘ V.view = f := funext fun z => hread _ _ (V.repeat_eq z)
    have hv := congrArg (fun ρ : Measure Y => ∫ z, f z ∂ρ) hy
    rw [integral_map V.measurable.aemeasurable hf.measurable.aestronglyMeasurable,
      integral_map (V.measurable.comp hg).aemeasurable hf.measurable.aestronglyMeasurable] at hv
    have hfv : ∀ z, f (V.view z) = f z := congrFun ht
    simp only [Function.comp_apply,hfv] at hv
    exact hv.trans (Kernel.integral_comp (η := K) (κ := L) (a := d y)
      (f := f ∘ g) ((show Check f 1 from ⟨hf.measurable,fun z => by
        rw [abs_of_nonneg (hf.lower z)]; exact hf.upper z⟩).comp hg |>.integrable _))
  have hw' : L ∘ₘ ν.map d = μ := by
    rw [← hu]
    exact (condDistrib_comp_map hm.aemeasurable measurable_id.aemeasurable).trans Measure.map_id
  refine Eq.trans (integral_map hd.aemeasurable (hz.averaged L).1.aestronglyMeasurable).symm ?_
  have hi : Integrable Z (L ∘ₘ ν.map d) := hw'.symm ▸ hz.integrable _
  rw [Measure.comp_eq_comp_const_apply] at hi hw'
  exact (Kernel.integral_comp hi).symm.trans (by rw [hw'])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Hit
end
