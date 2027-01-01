module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Gauge.Compare

/-! Apply the same physical display to both estimates on a selected child. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical


open UniqueCFT.Report (Law)
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Balance
open Meet.Taylor (table)
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
open Actual.Update.Ring
open Real (exp)
local notation "Ω" => SpinConfiguration 2


namespace Gauge

open Actual.Update
open Actual.Ancestor.Marginal.Trim (stem stem_cut bud_read)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Recovery.Layer.Band.Tree (grouped)
local notation "τ" => StatisticalMechanics.move
variable {A U : Type} {m N s d k : ℕ} {u : Site} {P : Precision}
    {δ D c C ρ : ℝ} {ν : ProbabilityMeasure Ω}

open Tier (duo)
open Recovery.Layer.Band.Tree (grouped)

theorem physical (hν : IsFreeBoundaryState betaChi ν)
    (m d k : ℕ) (hk : 0 < k) (hd : 0 < δ) (D : ℝ) :
    ∃ ρ > (0:ℝ), ∀ᶠ s : ℕ in atTop,
      ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
        {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
        (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)
        {H V : Layers A},
        Step ν hc q z (display hν).choose → Decays q (input d k) δ D H →
        Decays q (input d k) δ D V → ∀ i : ↥(box m),
        Moment (table z hz (box (s+1))) k (exp (-(ρ*s)))
          (fun x => sample hc hq d H i V (s+1) x -
            sample hc hq d H i V s (extract (Nat.le_succ s) x)) ∧
        ∀ (u : ↥(box 1)) (h : τ u.val (box s) ⊆ box (2*s)),
          Moment (table z hz (box (2*s))) k (exp (-(ρ*s)))
            (fun x => vary hc hq (2*s) d (fun _ => H)
              (stem {i} V s ∘ crop (block_place h m)) x - sample hc hq d H i V s (crop h x)) := by
  obtain ⟨c,hc,C,hC,hf⟩ := (display hν).choose_spec.2
  obtain ⟨ρ,hρ,hr⟩ := ready m d k hd hc D C
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hr,eventually_ge_atTop 1] with s hs hs' A _ _ _ _ q z K hi hq hz H V he hH hV i
  obtain ⟨P,hP⟩ := hs
  obtain ⟨L,F,O,κ,ε,hε,hF,hO,ho⟩ := he.reported
  let r := Route.last (Meet.Terminal.rule hi 0)
  obtain ⟨U,_,_,_,_,J,b,G,t⟩ := tracked r
  have hread : Reads (duo (grouped F m) J) O (b ∘ Prod.snd) := by
    rw [ho]
    exact reads_last t.channel _
  have hb := hf hF hO J b he.homogeneous hε hread
  exact compare t rfl hq hz hP he.homogeneous he.push hk hd hc hC.le hb hH hV i hs'

end Gauge


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
