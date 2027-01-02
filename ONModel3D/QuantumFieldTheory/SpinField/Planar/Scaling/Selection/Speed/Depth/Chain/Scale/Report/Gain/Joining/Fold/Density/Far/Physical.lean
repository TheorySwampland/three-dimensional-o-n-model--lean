module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Far.Record

/-! The annular estimate applies uniformly to every actual consecutive report, with its original noise threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Far

open Finset Reference UniqueCFT.Report
open Actual.Update
open Actual.Update.Ring
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Meet.Reading.Orbit.Insertion (Degree)
open Real (exp)
open scoped Classical

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Taylor (table kernel)
open PowerSeries (coeff)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Filter NonGaussian MeasureTheory

variable {A U : Type} {m N n r d s k : ℕ} {P : Precision} {δ D c C ρ : ℝ}
    {H : Layers A} {G : Word A (combine N m) → ℝ} {f : Word A n → ℝ}

open Chain.Scale.Report.Gain.Carrier.Tier (duo)
open Recovery.Layer.Band.Tree (grouped)

theorem physical_wide (B₀ : ℕ) {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (m d k : ℕ) (hk : 0 < k) (hd : 0 < δ) (D : ℝ) :
    ∃ ρ > (0:ℝ), ∀ᶠ s : ℕ in atTop,
      ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
        {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
        (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)
        {H : Layers A},
        Step ν hc q z (display hν).choose → Decays q (input d k) δ D H →
        ∀ {N n : ℕ}, s ≤ N → N ≤ B₀*s → ∀ hn : n ≤ N, n ≤ Actual.Update.Ring.start d s →
        ∀ {G : Word A (combine N m) → ℝ} {f : Word A n → ℝ}, Away m N s G →
        Moment (table q hq (box (combine N m))) (input d k) D G →
        Moment (table q hq (box n)) (input d k) 1 f →
        Moment (table z hz (box N)) k (exp (-(ρ*s)))
          (row hc hq N d (energy H (combine N m) + G) (f ∘ extract (hn.trans (le_combine ..))) -
            row hc hq N d (energy H (combine N m)) (f ∘ extract (hn.trans (le_combine ..)))) := by
  obtain ⟨c,hc,C,hC,hr⟩ := (display hν).choose_spec.2
  obtain ⟨ρ,hρ,hh⟩ := ready (m+B₀*width m) d k hd hc D C
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hh] with s hs A _ _ _ _ q z K hi hq hz H he hH N n hl hN hn hsmall G f
  obtain ⟨P,hP⟩ := hs
  obtain ⟨L,F,O,κ,ε,hε,hF,hO,ho⟩ := he.reported
  obtain ⟨U,_,_,_,_,J,b,B,t⟩ := tracked (Route.last (Meet.Terminal.rule hi 0))
  have hread : Reads (duo (grouped F m) J) O (b ∘ Prod.snd) := by
    rw [ho]
    exact reads_last t.channel _
  exact compare_size t rfl hq hz H hP (hr hF hO J b he.homogeneous hε hread)
    he.homogeneous he.push hk hd hc hC.le hH hl (clearance m B₀ hN) hn hsmall

theorem physical {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (m d k : ℕ) (hk : 0 < k) (hd : 0 < δ) (D : ℝ) :
    ∃ ρ > (0:ℝ), ∀ᶠ s : ℕ in atTop,
      ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
        {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
        (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)
        {H : Layers A},
        Step ν hc q z (display hν).choose → Decays q (input d k) δ D H →
        ∀ {N n : ℕ}, s ≤ N → N ≤ 16*s → ∀ hn : n ≤ N, n ≤ Actual.Update.Ring.start d s →
        ∀ {G : Word A (combine N m) → ℝ} {f : Word A n → ℝ}, Away m N s G →
        Moment (table q hq (box (combine N m))) (input d k) D G →
        Moment (table q hq (box n)) (input d k) 1 f →
        Moment (table z hz (box N)) k (exp (-(ρ*s)))
          (row hc hq N d (energy H (combine N m) + G) (f ∘ extract (hn.trans (le_combine ..))) -
            row hc hq N d (energy H (combine N m)) (f ∘ extract (hn.trans (le_combine ..)))) :=
  physical_wide 16 hν m d k hk hd D

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Far
end
