module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Physical

/-! The sensor threshold used here is independent of all orders,
moments and choices of interior translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate

open Finset UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract group le_combine)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open StatisticalMechanics (mem_move)
open Actual.Update
open Actual.Update.Ring
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A U Z : Type} {m N n s l r a d k : ℕ} {u v : Site}
    {h : τ u (box s) ⊆ box N}
    {b : Word A m × U → Z} {P : Precision}
    {H : Layers A} {R : Finset (Fin (d+1))}

open Reference
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Taylor (table)
open Real (exp)

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {T : Route A (Word A m)} {J : Word A m → Law U} {β : U → A}
    {G : Book (Word A m) U} {δ D c C ρ : ℝ}
    (t : Track A T J β G) (ht : T.kernel = Meet.Terminal.rule hc 0)
    (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)

open Filter MeasureTheory NonGaussian
open Recovery.Layer.Band.Tree (grouped)
open Chain.Scale.Report.Gain.Carrier.Tier (duo)
open Real (exp)

local notation "Ω" => SpinConfiguration 2

theorem physical {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν)
    (m d k : ℕ) (hk : 0 < k) (hd : 0 < δ) (D : ℝ) :
    ∃ ρ > (0:ℝ), ∀ᶠ s : ℕ in atTop,
      ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
        {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
        (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)
        {H : Layers A},
        Step ν hc q z (display hν).choose → Decays q (input d k) δ D H →
        ∀ {n l : ℕ} {u : Site} (h : τ u (box s) ⊆ box (2*s)), u ∈ box l → 4*l ≤ Update.Ring.start d s →
          span d*n ≤ s → ∀ (hn : n ≤ s) (hv : τ (width m • u) (box n) ⊆ box (2*s))
          {f : Word A n → ℝ}, Moment (table q hq (box n)) (input d k) 1 f →
        Moment (table z hz (box (2*s))) k (exp (-(ρ*s)))
          (fun x => posterior hc hq (2*s) d H (f ∘ crop hv) x -
            posterior hc hq s d H (f ∘ extract hn) (crop h x)) := by
  obtain ⟨c,hc,C,hC,hf⟩ := (display hν).choose_spec.2
  obtain ⟨ρ,hρ,hr⟩ := ready m d k hd hc D C
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hr] with s hs A _ _ _ _ q z K hi hq hz H he hH n l u h hu hl hn hn' hv f hh
  obtain ⟨P,hP⟩ := hs
  obtain ⟨L,F,O,κ,ε,hε,hF,hO,ho⟩ := he.reported
  let r := Route.last (Meet.Terminal.rule hi 0)
  obtain ⟨U,_,_,_,_,J,b,G,t⟩ := tracked r
  have hread : Reads (duo (grouped F m) J) O (b ∘ Prod.snd) := by
    rw [ho]
    exact reads_last t.channel _
  have hb := hf hF hO J b he.homogeneous hε hread
  exact accurate t rfl hq hz hP he.homogeneous he.push hk hd hc hC.le hb hH h hu hl hn hn' hv hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate
end
