module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Shift.Ready

/-! For the measured physical step, the posterior of an entire translated block agrees with the translated posterior up to an exponentially small moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Shift

open Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract group le_combine child)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open StatisticalMechanics (mem_move)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update
open Actual.Update.Ring
open Actual.Ancestor.Marginal
open Meet.Taylor (table)
open Real (exp)
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A U : Type} {m N n s r d k : ℕ} {u : Site}
    {P : Precision} {H V : Layers A} {δ D : ℝ}
open Actual.Ancestor.Marginal.Slide (image turn Fits port)
open Actual.Ancestor.Marginal.Trim (pull stem_cut limited_cut stem bud bud_read limited limited_full)
open Filter MeasureTheory NonGaussian
open Recovery.Layer.Band.Tree (grouped)
open Tier (duo Route)

local notation "Ω" => SpinConfiguration 2

theorem physical {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν)
    (m d k : ℕ) (hk : 0 < k) (hd : 0 < δ) (D : ℝ) (a : ℕ) (ha : 8 ≤ a) :
    ∃ ρ > (0:ℝ), ∀ᶠ s : ℕ in atTop,
      ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
        {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
        (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)
        {H V : Layers A},
        Step ν hc q z (display hν).choose → Decays q (input d k) δ D H →
        Decays q (input d k) δ D V → ∀ {u : Site}, u ∈ box s →
        ∀ hfine : τ (width m • u) (box (combine s m)) ⊆ box (combine (a*s) m),
        ∀ h : τ u (box s) ⊆ box (a*s),
        Moment (table z hz (box (a*s))) k (exp (-(ρ*s)))
          (fun x => moved hc hq d H V hfine x - Fold.Potential.mixed hc hq s d H V (crop h x)) := by
  obtain ⟨c,hc,C,hC,hf⟩ := (display hν).choose_spec.2
  obtain ⟨ρ,hρ,hr⟩ := ready (a*(m+1)) d k hd hc D C
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hr,eventually_ge_atTop 1] with s hs hs' A _ _ _ _ q z K hi hq hz H V he hH hV u hu h₁ h₂
  obtain ⟨P,hP⟩ := hs
  obtain ⟨L,F,O,κ,ε,hε,hF,hO,ho⟩ := he.reported
  let r := Route.last (Meet.Terminal.rule hi 0)
  obtain ⟨U,_,_,_,_,J,b,G,t⟩ := tracked r
  have hread : Reads (duo (grouped F m) J) O (b ∘ Prod.snd) := by
    rw [ho]
    exact reads_last t.channel _
  have hb := hf hF hO J b he.homogeneous hε hread
  exact precise t rfl hq hz hP hb he.homogeneous he.push hk hd hc hC.le hH hV ha hs' hu h₂ h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Shift
end
