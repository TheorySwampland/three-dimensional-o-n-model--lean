module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Nested

/-! It suffices to expand the limiting finite charts, with an
outer truncation error tending to zero. No exponential speed is
required for either approximation limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Finset Filter Reference Carrier MeasureTheory
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Reflect.Readout (expect)
open Translation (Tilt Positive Approximates Tilted)
open scoped Classical Topology

variable {B U : Type} [Fintype B] {m N : ℕ}
    [Fintype U] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U} {t : Balance.Track B ρ J b G}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {T : ℕ → Tilt (Word B m)} {s : ℝ} {K : ℕ → Word B m → Law B}

variable {f : Joining.Experiment.Family (ℕ × ℕ) B ν m}
    (a : ∀ j, (f.volume t j).Readings)
    (he : f.Expands (atTop.curry atTop))
    (h : Approximates T (fun j => (f.volume t j).unweighted))
    (ht : Joining.Experiment.Priced f T s)
    (hp : ∀ᶠ n in atTop, Positive (T n) s)
    (hc : Growth.Prepared (atTop.curry atTop) (f.trial t) K)

open Shield.Frontier.Letter (Register)
open Meet.Taylor (table)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {X : Type} {L M : ℕ} {η C F : ℝ} {q : Letters B} {hq : Trace.Strict q}

def Charts (X : Type) (T : ℕ → Tilt (Word B m)) (s : ℝ) (J : Word B m → Law U)
    (b : U → B) (K : ℕ → Word B m → Law B) (hq : Trace.Strict q)
    (L M : ℕ) (η C F : ℝ) : Prop :=
  ∀ i : ℕ, ∀ S : Finset Site, S.Nonempty →
    (S.card:ℝ)*(((width m:ℝ)^M)⁻¹)^i ≤ η →
    ∀ g : (↥S → B) → ℝ, (∀ z, |g z| ≤ 1) →
      ∃ N : ℕ, ∃ hN : S ⊆ box N, ∃ x z : ℕ → ℝ,
        Tendsto z atTop (𝓝 ((table q hq S).mean g)) ∧
        Tendsto (fun n => chart (T n) s J b K i (inside hN g) - x n) atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ∃ d : ℕ, ∃ R : Register X, (∑ j ∈ range d, (R.stops j).card) ≤ S.card ∧
          Layer F L d (schedule C ((((width m:ℝ)^M)⁻¹)^i)) 0 R (x n) (z n)

include a he h ht hp hc in
theorem Charts.actual (hz : Charts X T s J b K hq L M η C F) :
    Actual X (atTop.curry atTop) (f.trial t) hq L M η C (F+1) := by
  apply actual_of_nested
  intro i S hS hi g hg
  obtain ⟨N,hN,x,z,hl,hx,hz⟩ := hz i S hS hi g hg
  refine ⟨x,z,hl,?_,hz⟩
  have hu := chart_limit a he h ht hp hc i hN hg
  have hf : Tendsto Prod.fst ((atTop : Filter ℕ).curry (atTop : Filter ℕ)) atTop :=
    tendsto_fst.mono_left curry_le_prod
  simpa only [Function.comp_def,sub_add_sub_cancel,add_zero] using hu.add (hx.comp hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
