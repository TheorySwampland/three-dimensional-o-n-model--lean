module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Grade.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Hit.Bound

/-! Lift each posterior test through both the hidden spin update and
the private output kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Grade

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r : X → Y} {d : Y → Y} {P : Kernel Y Y} [IsMarkovKernel P]
    {K : Kernel X X} [IsMarkovKernel K] {B : Kernel X Y} [IsMarkovKernel B]
open Shield.Raw (Reading)
open Shield.Frontier (Bounded Reads)
local notation "Check" => Stress.Fixed.Gap.Report.Test
variable {Z : X → ℝ} {M : ℝ} {V : Reading Y} [StandardBorelSpace X] [Nonempty X]
    [MeasurableEq Y] [MeasurableSpace.CountableOrCountablyGenerated Y Y]

structure Average (ν : Measure Y) (r : X → Y) (d : Y → Y) (V : Reading Y)
    (P : Kernel Y Y) (B : Kernel X Y) (C : Kernel Y X) : Prop where
  fixed : ∀ᵐ y ∂ν, ∀ᵐ x ∂C y, r x = d y
  exact_mean : ∀ᵐ y ∂ν, ∀ f, Bounded f → Reads V.view f →
    (∫ z, f z ∂P y) = ∫ x, (∫ q, f q ∂B x) ∂C y

theorem average (hd : Measurable d) (hr : Measurable r)
    (h : ν.map (fun y => (d y,V.view y)) = (μ ⊗ₘ B).map (fun x => (r x.1,x.2)))
    (hdd : ∀ y, d (d y) = d y) (hp : P ∘ₘ ν = ν) (hs : ∀ y, ∀ᵐ z ∂P y, d z = d y)
    (hx : ∀ y, P (d y) = P y) (hk : K ∘ₘ μ = μ) (ht : ∀ x, ∀ᵐ z ∂K x, r z = r x)
    (hz : Check Z M) :
    ∃ C : Kernel Y X, IsMarkovKernel C ∧ Average ν r d V P (B ∘ₖ K) C ∧
      (∫ y, ∫ x, Z x ∂C y ∂ν) = ∫ x, Z x ∂μ := by
  let L := condDistrib id r μ
  have hu := same_marginal hd V.measurable hr h
  have hw := Hit.fixed μ hr
  rw [hu] at hw
  have hl := conditional hd V.measurable hr h hdd hp hs hx hk ht
  rw [← Kernel.comp_assoc] at hl
  refine ⟨L.comap d hd,inferInstance,⟨ae_of_ae_map hd.aemeasurable hw,?_⟩,?_⟩
  · filter_upwards [ae_of_ae_map hd.aemeasurable hl] with y hy
    intro f hf hread
    change P.map V.view (d y) = ((B ∘ₖ K) ∘ₖ L) (d y) at hy
    rw [Kernel.map_apply _ V.measurable,hx] at hy
    have hv := congrArg (fun ρ : Measure Y => ∫ z, f z ∂ρ) hy
    rw [integral_map V.measurable.aemeasurable hf.measurable.aestronglyMeasurable] at hv
    have hfv : ∀ z, f (V.view z) = f z := fun z => hread _ _ (V.repeat_eq z)
    simp only [hfv] at hv
    exact hv.trans (Kernel.integral_comp (η := B ∘ₖ K) (κ := L) (a := d y) (hf.integrable _))
  have hw' : L ∘ₘ ν.map d = μ := by
    rw [← hu]
    exact (condDistrib_comp_map hr.aemeasurable measurable_id.aemeasurable).trans Measure.map_id
  refine Eq.trans (integral_map hd.aemeasurable (hz.averaged L).1.aestronglyMeasurable).symm ?_
  have hi : Integrable Z (L ∘ₘ ν.map d) := hw'.symm ▸ hz.integrable _
  rw [Measure.comp_eq_comp_const_apply] at hi hw'
  exact (Kernel.integral_comp hi).symm.trans (by rw [hw'])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Grade
end
