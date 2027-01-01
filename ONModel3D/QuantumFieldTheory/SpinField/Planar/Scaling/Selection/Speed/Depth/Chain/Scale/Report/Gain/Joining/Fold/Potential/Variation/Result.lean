module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Variation.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Variation.Scale

/-! The marked column represents the actual directional derivative modulo translations at arbitrary power precision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Variation

open Filter Finset MeasureTheory NonGaussian Reference
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Tier (zeroMean decays_sub)
open Chain.Scale.Report.Gain.Carrier.Balance
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers)
open Actual.Update.Power (extract weight center)
open Actual.Update.Ring (Step)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (Hilbert)
open Real (exp)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η e D c C : ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m d k : ℕ} {q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {hq : ∀ S x, 0 < entries q S x} {H V : Layers A}

open Meet (PositiveScale)

theorem result {I : Type} {l : Filter I} {y : I → ℝ} (hy : PositiveScale l y)
    (hν : IsFreeBoundaryState betaChi ν) (hη : η ≤ (display hν).choose)
    (hp : Update.Ring.Physical ν η) (m d k : ℕ) (hk : 1 ≤ k) (he : 0 < e) (hD : 0 < D) :
    ∃ ρ > (0:ℝ), ∀ n : ℕ, ∃ v : ℕ, ∀ᶠ i in l,
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)
      (hh : Homogeneous z) {H V : Layers A},
      Step ν hc q z η → Decays q (need d (2*k)) e D H → Decays q (need d (2*k)) e D V →
      ApproxShifts hh hz (2*k) ρ (y i^(-(v:ℝ))) (y i^n)
        (summed z (gap hc hq z d H V)) := by
  obtain ⟨ρ,hρ,M,hM,C,hC,ht⟩ := compare hν hη hp m d k hk he hD
  refine ⟨ρ,hρ,fun n => ?_⟩
  obtain ⟨L,v,hL,hv⟩ := choose_radius hy hρ hM hC n
  refine ⟨v,?_⟩
  filter_upwards [hL.eventually ht,hv] with i hi hv A _ _ _ _ q z K hc hq hz hh H V hs hH hV
  exact (hi hc hq hz hh hs hH hV).mono le_rfl hv.1 hv.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Variation
end
