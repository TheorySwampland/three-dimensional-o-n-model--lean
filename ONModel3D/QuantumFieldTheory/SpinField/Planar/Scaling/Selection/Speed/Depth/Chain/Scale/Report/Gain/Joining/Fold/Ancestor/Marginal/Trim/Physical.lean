module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Trim.Ready


/-! Uniform localization at every parent whose partial block contributes. The threshold is the original one on the same sensor display. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Trim

open Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract group le_combine child)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open StatisticalMechanics (mem_move)
open Actual.Update
open Actual.Update.Ring
open Meet.Taylor (table)
open Real (exp)
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A U I : Type} {m N n s r d k : ℕ} {u v : Site}
    {P : Precision} {H : Layers A} {δ D : ℝ}

open Filter MeasureTheory NonGaussian
open Recovery.Layer.Band.Tree (grouped)
open Tier (duo Route)

local notation "Ω" => SpinConfiguration 2

theorem physical {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν)
    (m d k : ℕ) (hk : 0 < k) (hd : 0 < δ) (D : ℝ) :
    ∃ ρ > (0:ℝ), ∀ᶠ s : ℕ in atTop,
      ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
        {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
        (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)
        {H : Layers A},
        Step ν hc q z (display hν).choose → Decays q (input d k) δ D H →
        ∀ {N : ℕ} {u : Site}, s ≤ N → N ≤ 16*s → u ∈ box N →
        ∀ h : τ u (box s) ⊆ box N,
        Moment (table z hz (box N)) k (exp (-(ρ*s)))
          (fun x => Node.charge hc hq N d u H x - window hc hq H d N s u (crop h x)) := by
  obtain ⟨c,hc,C,hC,hf⟩ := (display hν).choose_spec.2
  obtain ⟨ρ,hρ,hr⟩ := ready (8*(m+1)) d k hd hc D C
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hr] with s hs A _ _ _ _ q z K hi hq hz H he hH N u hs' hN hu h
  obtain ⟨P,hP⟩ := hs
  obtain ⟨L,F,O,κ,ε,hε,hF,hO,ho⟩ := he.reported
  let r := Route.last (Meet.Terminal.rule hi 0)
  obtain ⟨U,_,_,_,_,J,b,G,t⟩ := tracked r
  have hread : Reads (duo (grouped F m) J) O (b ∘ Prod.snd) := by
    rw [ho]
    exact reads_last t.channel _
  have hb := hf hF hO J b he.homogeneous hε hread
  exact precise t rfl hq hz hP hb he.homogeneous he.push hk hd hc hC.le hH h hu hs' hN

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Trim
end
