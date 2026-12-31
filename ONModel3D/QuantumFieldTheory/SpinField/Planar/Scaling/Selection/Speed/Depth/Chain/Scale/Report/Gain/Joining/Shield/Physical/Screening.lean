module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Initial.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Rate

/-! Apply the two comparisons to the actual weighted spin volume.
The event for a fixed probe is the same in the sparse and raw
estimates. The constants of the tilt enter only the final depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics
open Growth.Private (Volume)
open LayerBridge.Exterior (read)
open Raw (Probe Evidence)
open Real (exp)

namespace Physical

variable {B U T Y : Type} [Fintype B] [Fintype U] {m : ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {ε D χ H z a θ : ℝ} {L : Layout T} {r₀ d V : ℕ}

structure Screening (A : Volume ν B U m) (L : Layout T) (P : T → Probe A.region A.State)
    [MeasurableSpace Y] (r : T → A.State → Y) (r₀ d : ℕ) (θ D χ ε : ℝ) where
  zone : Region L A.index r₀
  fits : zone.Fits (read A.region) A.book
  wall : ∀ i, L.pivot ≤ L.level i → zone.Sees i (P i).wall
  local_hit : ∀ i, L.pivot ≤ L.level i → (∫ x, (P i).hit θ x ∂A.base.law) ≤ ε
  fixed : ∀ i, L.level i ≤ L.last → (P i).fixed = Evidence.record (r i)
  inside : ∀ i, L.level i ≤ L.last → zone.Sees i (P i).fixed
  upper : Copies zone ν A.base A.tilt r D χ ε (fun i => L.level i + d < L.pivot)
  lower : Copies zone ν A.base A.tilt r D χ ε (fun i => L.pivot ≤ L.level i + d)

namespace Screening

variable [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {A : Volume ν B U m} {P : T → Probe A.region A.State}
    {r : T → A.State → Y} {C : T → Finset (Finset T)}
    (h : Screening A L P r r₀ d θ D χ ε)

include h in
theorem sparse (hp : Price ν r₀ H z) (hε : 0 ≤ ε) (he : ε + ε ≤ exp (-H))
    (ha : 0 ≤ a) (hd : 0 ≤ D) (hx : 0 ≤ χ) (hu : χ ≤ 1)
    (hz : 2*(D+2*a) ≤ z*χ) :
    Sparse (Raw.survey P θ C) L A.weight.law A.base.law ε (exp (-a)) :=
  sparse_of_groups (μ := A.weight.law) (d := d) hp he ha hd hx hz
    (Copies.grouped (u := h.zone) h.upper A.free hε hx hu h.fixed h.inside)
    (Copies.grouped (u := h.zone) h.lower A.free hε hx hu h.fixed h.inside)

omit [Fintype Y] [MeasurableSingletonClass Y] in
include h in
theorem deep [MeasurableSpace.CountableOrCountablyGenerated
    (Pattern 2 A.region × A.State) (Pattern 2 A.region × A.State)]
    (hp : Price ν r₀ H z) (he : ε ≤ exp (-H)) (hz : 4*a ≤ z) :
    Deep (Raw.survey P θ C) L A.weight.law A.base.law ε (exp (-a)) :=
  h.fits.raw A.free A.rows hp hz he h.wall (fun i _ => h.inside i)
    (fun i hi => (h.local_hit i hi).trans he)

end Screening

theorem depth (A : Volume ν B U m) (ha : 0 < a) (M W V : ℕ) :
    ∃ N : ℕ, ∀ {T : Type} (L : Layout T), L.pivot = M → L.width = W → N ≤ L.last →
      (∀ I : Finset T, (I.filter fun i => L.level i < L.pivot).card ≤ V) →
      Reserve L A.weight.law A.base.law (exp (-a)) (A.right / A.left) V := by
  have hq := Real.exp_pos (-a)
  have hu := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  obtain ⟨N,hN⟩ := enough_depth hq hu (div_pos A.tilt.upper A.tilt.lower) M W V
  refine ⟨N,?_⟩
  intro T L hp hw hn hf
  subst M W
  exact A.tilt.reserve A.base hq hu.le V hf (hN _ hn)

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
