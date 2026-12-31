module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Paired
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Screen

/-! Prepare the stationary side of the actual comparison. The
positive-part test and the calibrated charge have literally the
same potential, before the final finite group average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage

open Filter Finset Reference
open Recovery.Letter (Word)
open Carrier.Contact (Words)
open scoped Topology Classical

open Carrier
open Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Carrier.Balance (NormLE Schedule Charged)
open Carrier.Tier (Route Slim)
open Real (exp)

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m k M C₀ L₀ k₀ : ℕ} {K₀ c₀ d D c C κ : ℝ} {K : Channel (width m) A}
    {r : Route A (Word A m)} {μ : Schedule} {l : Filter ℕ} {z : ℕ → Letters A}
    {hz : ∀ i, Trace.Strict (z i)} {W : ∀ i, Hilbert (z i)}

open Recovery.Letter.Restart.Symmetry (Group3)
open Reflect.Readout (Reflected Separated)
open Reflect.Window (Standing scale)

theorem stationary {β : Group3 →* Equiv.Perm A} (w : ℕ → ℝ) (n : ℕ)
    (hc : Meet.Mixing.Interior K) (hr : r.kernel = Meet.Terminal.rule hc 0)
    (hκ : 0 < κ) (hh : ∀ᶠ i in l, Homogeneous (z i)) (hl : ∀ᶠ i in l, Lower (z i) κ)
    (hs : ∀ᶠ i in l, K.push (z i) = z i)
    (ht : ∀ᶠ i in l, Tier.Symmetric β (z i) ∧ Reflected (z i) β)
    (hd : 0 < d) (hD : 0 < D) (ha : ∀ᶠ i in l, covers r (z i) d D)
    (hM : 3 ≤ M) (hc₀ : 0 < c₀)
    (hw : ∀ᶠ i in l, Trial.Whole (z i) (canon (hz i) (W i)) M C₀ L₀ K₀ k₀ c₀)
    (hm : Moments l hz W) (hu : Updates β μ r K l hz W)
    (hg : ∀ σ ∈ Set.Ioc (0:ℝ) 1, ∀ c > (0:ℝ), ∀ J > (0:ℝ), ∀ L : ℝ,
      ∀ᶠ x in Gain.sample l w n L, Separated (z x.1.1) (scale σ x) c J) :
    ∃ α > (0:ℝ), ∃ B > (0:ℝ),
      Standing β K r κ α B l w n z (fun i => canon (hz i) (W i)) ∧
      Paired β K hκ μ r l z (fun i => canon (hz i) (W i)) := by
  obtain ⟨α,hα,B,hB,C,hC,hjoint⟩ := screened hc hr hd hD hκ
  have hj := (hh.and (hl.and (hs.and ha))).mono fun i hi =>
    hjoint (z i) hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  refine ⟨α,hα,B,hB,⟨hh.and (hl.and hs),ht,hj.mono (fun _ hi => hi.1),
    trials hM hc₀ hh (.of_forall hz) hw,hg⟩,?_⟩
  refine paired hκ hh hl hs (ht.mono fun _ hi => hi.1) (fun _ hk => ?_)
    ⟨α,hα,B,hB,hj.mono (fun i hi => hi.2.1 (hz i) μ)⟩ hm hu
  exact hm.calibrated hκ hh hl (half_pos hd) hC (hj.mono fun _ hi => hi.2.2) hc₀ hw hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
