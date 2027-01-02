module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Nest.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Physical

/-! The same sensor threshold controls every fixed dilation, moment and coefficient used in the change of law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Nest

open Filter Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Taylor (table kernel)
open Meet.Reading.Orbit.Insertion (Degree)
open Critical.Cut (box_subset)
open Actual.Update (Layers)
open Actual.Update.Ring
open Real (exp)
open scoped Classical

variable {A U Z : Type} {m N r k d s n : ℕ} {P : Precision} {δ D : ℝ}
    {H V W : Layers A}

open MeasureTheory NonGaussian
open Recovery.Layer.Band.Tree (grouped)
open Chain.Scale.Report.Gain.Carrier.Tier (duo)

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {η : ℝ} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {hq : ∀ S x, 0 < entries q S x} {hz : ∀ S x, 0 < entries z S x}

theorem physical (hν : IsFreeBoundaryState betaChi ν) (hη : η ≤ (display hν).choose)
    (L m d k : ℕ) (hk : 0 < k) (hδ : 0 < δ) (D : ℝ) :
    ∃ ρ > (0:ℝ), ∀ᶠ s : ℕ in atTop,
      ∀ {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
        (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)
        {H V : Layers A}, Step ν hc q z η → Decays q (input d k) δ D H →
        Decays q (input d k) δ D V → ∀ N (h : s ≤ N), N ≤ L*combine s m →
      ∀ {F : Word A (combine s m) → ℝ}, Test q m s (Update.Ring.start d s) (input d k) δ D F →
      Moment (table z hz (box N)) k (exp (-(ρ*s)))
        (fun x => PowerSeries.coeff d (response hc hq h H V F x) -
          Update.vary hc hq s d (fun _ => H + V) F (extract h x)) := by
  obtain ⟨c,hc,C,hC,hd⟩ := (display hν).choose_spec.2
  obtain ⟨ρ,hρ,hr⟩ := ready_wide L m d k hδ hc D C
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hr] with s hs q z K hi hq hz H V he hH hV N h hN F hF
  obtain ⟨P,hP,hw⟩ := hs
  obtain ⟨l,F₀,O,κ,ε,hε,hF₀,hO,ho⟩ := he.reported
  let r := Route.last (Meet.Terminal.rule hi 0)
  obtain ⟨U,_,_,_,_,J,b,G,t⟩ := tracked r
  have hread : Reads (duo (grouped F₀ m) J) O (b ∘ Prod.snd) := by
    rw [ho]
    exact reads_last t.channel _
  have hd' := hd hF₀ hO J b he.homogeneous (hε.trans hη) hread
  exact control hP t rfl he.homogeneous he.push hk hδ hc hC.le hd' hH hV h (hw N hN) hF

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Nest
end
