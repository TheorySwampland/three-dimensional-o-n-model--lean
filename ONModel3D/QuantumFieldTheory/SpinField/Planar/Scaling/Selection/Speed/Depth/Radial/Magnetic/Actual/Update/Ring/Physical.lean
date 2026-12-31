module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Control

/-! Uniform localization on all actual consecutive reports. The
sensor threshold is chosen once, before the order, the input moment
and the exponential decay rate. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring

open Filter Finset MeasureTheory NonGaussian Reference
open Recovery.Layer.Band.Tree (combine grouped)
open Recovery.Letter (Word Sensor)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays Reported)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Tier (Route coarse duo)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {q z : Letters A} {K : Channel (width m) A} {ν : ProbabilityMeasure Ω}

structure Step (ν : ProbabilityMeasure Ω) (hc : Meet.Mixing.Interior K)
    (q z : Letters A) (η : ℝ) : Prop where
  homogeneous : Homogeneous q
  push : K.push q = z
  reported : ∃ (L : ℕ) (P : Sensor A 0 L) (O : Sensor A 0 (combine m L)) (κ ε : ℝ),
    ε ≤ η ∧ Reported ν q P κ ε ∧ Reported ν z O κ ε ∧
      O = coarse (grouped P m) (Meet.Terminal.rule hc 0)

def Physical (ν : ProbabilityMeasure Ω) (η : ℝ) : Prop :=
  ∀ m d k : ℕ, 0 < k → ∀ δ > (0:ℝ), ∀ D : ℝ,
    ∃ ρ > (0:ℝ), ∀ᶠ s : ℕ in atTop,
      ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
        {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
        (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)
        {H : Layers A},
        Step ν hc q z η → Decays q (input d k) δ D H → Accurate hc hq hz H d k s ρ

theorem physical (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), Physical ν η := by
  obtain ⟨η,hη,c,hc,C,hC,hd⟩ := display hν
  refine ⟨η,hη,?_⟩
  intro m d k hk δ hδ D
  obtain ⟨ρ,hρ,hr⟩ := ready m d k hδ hc D C
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hr] with s hs A _ _ _ _ q z K hi hq hz H he hH
  obtain ⟨P,hP⟩ := hs
  obtain ⟨L,F,O,κ,ε,hε,hF,hO,ho⟩ := he.reported
  let r := Route.last (Meet.Terminal.rule hi 0)
  obtain ⟨U,_,_,_,_,J,b,G,t⟩ := tracked r
  have hread : Reads (duo (grouped F m) J) O (b ∘ Prod.snd) := by
    rw [ho]
    exact reads_last t.channel _
  have hd' := hd hF hO J b he.homogeneous hε hread
  exact hP.accurate t rfl he.homogeneous he.push hk hδ hc hC.le hd' hH

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring
