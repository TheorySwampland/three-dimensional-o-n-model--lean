module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Mixed

/-! The same sensor threshold as the unmarked comparison controls the mixed insertion at every degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Taylor (table)
open Actual.Update
open Actual.Update.Ring
open Real (exp)

open Recovery.Layer.Band.Tree (grouped)
open Recovery.Letter (Sensor)
open Chain.Scale.Report.Gain.Carrier.Tier (duo)

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {η : ℝ}

def Screen (ν : ProbabilityMeasure Ω) (η : ℝ) : Prop :=
  ∀ m d k : ℕ, 0 < k → ∀ δ > (0:ℝ), ∀ D : ℝ,
    ∃ ρ > (0:ℝ), ∀ᶠ s : ℕ in atTop,
      ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
        {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
        (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)
        {H V : Layers A},
        Step ν hc q z η → Decays q (input d k) δ D H → Decays q (input d k) δ D V →
        Close hc hq hz H V d k s ρ

theorem screen (hν : IsFreeBoundaryState betaChi ν) (hη : η ≤ (display hν).choose) :
    Screen ν η := by
  obtain ⟨_,c,hc,C,hC,hd⟩ := (display hν).choose_spec
  intro m d k hk δ hδ D
  obtain ⟨ρ,hρ,hr⟩ := ready m d k hδ hc D C
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hr] with s hs A _ _ _ _ q z K hi hq hz H V he hH hV
  obtain ⟨P,hP⟩ := hs
  obtain ⟨L,F,O,κ,ε,hε,hF,hO,ho⟩ := he.reported
  let r := Route.last (Meet.Terminal.rule hi 0)
  obtain ⟨U,_,_,_,_,J,b,G,t⟩ := tracked r
  have hread : Reads (duo (grouped F m) J) O (b ∘ Prod.snd) := by
    rw [ho]
    exact reads_last t.channel _
  have hd' := hd hF hO J b he.homogeneous (hε.trans hη) hread
  exact mixed_close hP t rfl he.homogeneous he.push hk hδ hc hC.le hd' hH hV


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
