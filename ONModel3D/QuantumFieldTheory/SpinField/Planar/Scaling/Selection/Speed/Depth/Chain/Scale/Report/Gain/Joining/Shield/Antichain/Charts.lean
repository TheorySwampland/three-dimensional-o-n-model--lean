module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.AtStop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Occurrence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Limit

/-! The real measured chart uses the installed finite rule at every layer. Its terminal target may depend on the finite volume and is passed to the limit only for the fixed observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw

open Finset Filter Reference Carrier MeasureTheory
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extent group)
open Recovery.Letter.Restart.Symmetry (Group3)
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Calibration (Adjustment)
open Translation (Tilt Positive)
open scoped Classical Topology

variable {A E : Type} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m r M N : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    {hc : Meet.Mixing.Interior K} {δ F H : ℝ} {R : Adjustment A E m r}
    {cap : Experiment.Capacity hc F δ H} {p : Law A}
    (e : Experiment.Installed cap R p β M (atTop : Filter ℕ))

local notation "L" => (fun i => rule (e.series.interior i) 0)
open Reflect.Readout (expect)
open Translation (weight weighted weight_support)
variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {T : ℕ → Tilt (Word A m)} {s : ℝ} (J : Word A m → Law A)
open Precision.Chart (valuation represents exposed)
open Precision.Circuit.Cylinder
open Precision.Partition (Objects)
open Translation.Packet (capacity)
open Stop (Carried envelope)
open Real (exp log)
open Meet.Taylor (table)
open StatisticalMechanics (eventually_subset_box)
attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {q : Letters A} {hq : Trace.Strict q} {H₀ Z η C q₁ K₀ : ℝ}
    {w M₀ : ℕ} {d R₀ : ℕ → ℕ}
    {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (O : ∀ n : ℕ, ContinuousMultilinearMap ℝ (fun _ : ↥(box (R₀ n)) => D) ℝ)
    (U : ∀ n : ℕ, ↥(box (R₀ n)) → Word A m → D) (G : ∀ n : ℕ, ↥(box (R₀ n)) → A → D)
    (P : ℕ → ℕ → Objects)

set_option maxHeartbeats 1200000

theorem single_charts (hr : Tendsto R₀ atTop atTop) (hd : Tendsto d atTop atTop)
    (hz : ∀ᶠ n in atTop, (T n).zone ⊆ box (R₀ n))
    (hp : ∀ᶠ n in atTop, Positive (T n) s)
    (hu : ∀ᶠ n in atTop, represents (O n) J (U n)
      (fun i => Precision.Chart.price (T n) s i.val) (G n))
    (ht : ∀ᶠ n in atTop, ∀ x : ↥(box (R₀ n)) → Word A m,
      O n (fun i => U n i (x i)) = exposed (T n) s (box (R₀ n)) x)
    (hH : 0 ≤ H₀) (hw : capacity H₀ ≤ w) (hZ : 0 ≤ Z)
    (he : ∀ᶠ n in atTop, ∀ j < d n, ∀ X ∈ P n j, Precision.Count.Connected H₀ X)
    (h₁ : 0 < q₁) (ha : Precision.Count.constant H₀ * exp (2-log (q₁^2)) ≤ 1/2)
    (hK : 0 ≤ K₀) (hb : 2 ≤ (width m:ℝ)) (hM : 0 < M₀)
    (hc₀ : Translation.Packet.allowance m H₀*K₀ ≤ C)
    (hb₀ : ∀ i : ℕ, ∀ S : Finset Site, S.Nonempty →
      (S.card:ℝ)*(((width m:ℝ)^M₀)⁻¹)^i ≤ η →
      ∀ f : (↥S → A) → ℝ, (∀ x, |f x| ≤ 1) →
      ∃ z : ℕ → ℝ, Tendsto z atTop (𝓝 ((Meet.Taylor.table q hq S).mean f)) ∧
        ∀ᶠ n in atTop, ∀ h : ∀ x ∈ S, (i,x) ∈ (charts (T n) (R₀ n) n).nodes,
          ∃ W, Carried (single h) H₀ (P n) (envelope m M₀ q₁ K₀) (d n) Z W ∧
          W i ∅ (valuation (O n) (G n)
            (central (e.rules n) (single_node h) (testAt h f)) /
            valuation (O n) (G n) (fun _ => 1)) (z n)) :
    Precision.Charts Site T s J id L hq w M₀ η C Z := by
  intro i S hS hi f hf
  obtain ⟨N,hN⟩ := (eventually_subset_box S).exists
  obtain ⟨z,hz₀,hz₁⟩ := hb₀ i S hS hi f hf
  refine ⟨N,hN,_,z,hz₀,Precision.Circuit.Cylinder.close e J hp i (Precision.inside hN f),?_⟩
  filter_upwards [occurs T hr i hN,hz,hp,hu,ht,he,hz₁,hd.eventually (eventually_ge_atTop i)]
    with n hn hnz hnp hnu hnt hne hn₁ hnd
  obtain ⟨W,hW,hW'⟩ := hn₁ hn.1
  exact ⟨_,at_stop (O n) J (U n) (G n) p hn.1 hN hnz hn.2 hnp hnu hnt (e.rules n) f
    hH hw hZ hne h₁ ha hK hb hM hc₀ hnd hW hW'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
