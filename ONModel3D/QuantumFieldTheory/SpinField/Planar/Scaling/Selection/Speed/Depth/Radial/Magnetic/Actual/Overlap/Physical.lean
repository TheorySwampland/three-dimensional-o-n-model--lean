module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Read
import Mathlib.Tactic.Linarith

/-! Use the original physical sensor threshold. The price on the
translation primitives may be exponentially large in the layer cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap

open Finset MeasureTheory Reference UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Real (exp)
open Actual.Update (Layers)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : Precision} {q : Letters A} {hq : ∀ S x, 0 < entries q S x}
    {hh : Homogeneous q} {m s n a N k d : ℕ} {δ D b M : ℝ}
    {H V : Layers A}
open Actual.Update
open Actual.Update.Ring
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Reading.Orbit.Insertion (Degree)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

open Selection.Speed.Depth.Radial.Magnetic.Word.Fold
open Filter NonGaussian
local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {η ρ c C : ℝ}
variable [Nonempty A] {z : Letters A} {K : Channel (width m) A}
    {hc : Meet.Mixing.Interior K} {hz : ∀ S x, 0 < entries z S x}

open Recovery.Layer.Band.Tree (grouped)
open Chain.Scale.Report.Gain.Carrier.Tier (duo)

def Stable (ν : ProbabilityMeasure Ω) (η : ℝ) : Prop :=
  ∀ m d k : ℕ, 2 ≤ k → ∀ δ > (0:ℝ), ∀ D : ℝ,
    ∃ ρ > (0:ℝ), ∀ᶠ s : ℕ in atTop,
      ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
        {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
        (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)
        {V H : Layers A} (hs : Step ν hc q z η),
        Decays q (input d k) δ D V → Decays q (input d k) δ D H →
        Couple.Shifts hs.homogeneous (input d k) (2*δ) (exp (δ*Update.Ring.start d s))
          (summed q V - summed q H) →
        Near hc hq hz V H d k s δ D ρ

theorem stable (hν : IsFreeBoundaryState betaChi ν) (hη : η ≤ (display hν).choose) :
    Stable ν η := by
  obtain ⟨_,c,hc,C,hC,hd⟩ := (display hν).choose_spec
  intro m d k hk δ hδ D
  obtain ⟨ρ,hρ,hr⟩ := ready m d k hδ hc D C
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hr] with s hs A _ _ _ _ q z K hi hq hz V H he hV hH hZ
  obtain ⟨P,hP⟩ := hs
  obtain ⟨L,F,O,κ,ε,hε,hF,hO,ho⟩ := he.reported
  let r := Route.last (Meet.Terminal.rule hi 0)
  obtain ⟨U,_,_,_,_,J,b,G,t⟩ := tracked r
  have hread : Reads (duo (grouped F m) J) O (b ∘ Prod.snd) := by
    rw [ho]
    exact reads_last t.channel _
  have hd' := hd hF hO J b he.homogeneous (hε.trans hη) hread
  refine near t rfl hq hz hP he.homogeneous he.push hk hδ hc hC.le hd' hV hH
    (by linarith only [hδ]) ?_ hZ
  rw [← Real.exp_add]
  refine le_trans ?_ hP.tail
  exact Real.exp_le_exp.mpr (by linarith only)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
