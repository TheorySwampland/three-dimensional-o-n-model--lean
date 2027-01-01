module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Predict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Decay.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Physical
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Start

/-! One report supplies the realization of the one-step predictor. The smallness
threshold is chosen before the moment and the degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial

open Finset Reference Real
open Reverse (Test normAt lift normAt_mono normAt_lift normAt_nonneg)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Posterior
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {n m N r R k j a P : ℕ} {p q : Letters A}
    {B C D E H c : ℝ} {f g : Test A N}

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open WordJet PowerSeries
open Meet.Reading (positive)
open Update.Power (Pair)
open Marginal.Grade (mean quotient)
open Meet.Taylor (table kernel)
open Recovery.Layer.Band.Tree (combine le_combine)
open UniqueCFT.Report (Law)

variable {s : ℕ} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)

open MeasureTheory NonGaussian Filter
open Chain.Scale.Report.Gain.Temporal (Realized)
open Update.Ring (Step)
variable [Nonempty A] {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}

def Supported (ν : ProbabilityMeasure (SpinConfiguration 2)) (η : ℝ) : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ C > (0:ℝ), ∃ c > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {m M n s : ℕ} {K : Channel (width m) A} {q : ℕ → Letters A} {κ ε : ℝ}
      (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ) (h : n ≤ M)
      (i : ℕ) (y : ℕ → Pair A s), 0 < m → ε ≤ η →
      Step ν hc (q i) (q (i+1)) ε → 4 ≤ n →
      Move (coefficient hc (positive (hq i) hκ) y 0) (q i) (q (i+1)) (le_refl n) h
        (2*r) r (2*r) r 1 (C*exp (-(c*n)))

theorem supported (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), Supported ν η := by
  obtain ⟨η,hη,h⟩ := Decay.space hν
  refine ⟨η,hη,fun r hr => ?_⟩
  obtain ⟨C,hC,c,hc',h⟩ := h r hr
  refine ⟨C,hC,c,hc',?_⟩
  intro A _ _ _ _ m M n s K q κ ε hc hκ hq hn i y hm hε hs h₄
  refine diagonal hc hκ hq i y hn (by omega) hs.push ?_
  obtain ⟨L,P,O,κ',δ,hδ,hP,hO,rfl⟩ := hs.reported
  have hv : Realized ν hc (q i) δ L 1 := by
    refine ⟨⟨L,le_rfl,P,hP.mass⟩,?_⟩
    intro t ht a ha
    obtain rfl : t = 0 := by omega
    intro N _
    refine ⟨fun _ => 0,fun _ => L,fun _ => P,fun x => ?_,?_⟩
    · simp only [hP.mass]
      exact tendsto_const_nhds
    exact .of_forall fun _ => hO.small a ha
  exact h (q := fun j => q (i+j)) hc hκ (fun j => hq (i+j)) hn hm (hδ.trans hε) hv hs.push h₄

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial
end
