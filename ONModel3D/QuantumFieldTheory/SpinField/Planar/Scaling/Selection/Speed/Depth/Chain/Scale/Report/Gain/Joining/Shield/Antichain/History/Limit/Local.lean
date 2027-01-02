module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Limit.Charts
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Box.Restricted

/-! Project the measured history on the original observable with the half-depth reserve already assigned. The restriction is on the observed set only. -/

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
local notation "b₀" => (width m:ℝ)

theorem approximate_restricted (hr : Tendsto R₀ atTop atTop) (hd : Tendsto d atTop atTop)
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
    (hb₀ : ∀ i : ℕ, ∀ S : Finset Site, S ⊆ box ((1+i)^2) → S.Nonempty →
      (S.card:ℝ)*(((width m:ℝ)^M₀)⁻¹)^i ≤ η →
      ∀ f : (↥S → A) → ℝ, (∀ x, |f x| ≤ 1) →
      ∃ z u v : ℕ → ℝ, Tendsto z atTop (𝓝 ((Meet.Taylor.table q hq S).mean f)) ∧
        Tendsto u atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ∀ h : ∀ x ∈ S, (i,x) ∈ (charts (T n) (R₀ n) n).nodes,
          ∃ W x y, Carried (single h) H₀ (P n) (envelope m M₀ q₁ (K₀ * (b₀^(i/2))⁻¹)) (d n) Z W ∧
            W i ∅ x y ∧ |valuation (O n) (G n)
              (central (e.rules n) (single_node h) (testAt h f)) /
              valuation (O n) (G n) (fun _ => 1) - x| ≤ u n ∧ |y-z n| ≤ v n) :
    Precision.Restricted Site T s J id L hq w M₀ η C Z := by
  intro i S hsize hS hi f hf
  obtain ⟨N,hN⟩ := (eventually_subset_box S).exists
  obtain ⟨z,u,v,hz₀,hu₀,hv₀,hz₁⟩ := hb₀ i S hsize hS hi f hf
  have hq₀ : 0 ≤ (b₀^(i/2))⁻¹ := inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _)
  have hK' := mul_nonneg hK hq₀
  have hfee : Translation.Packet.allowance m H₀ * (K₀ * (b₀^(i/2))⁻¹) ≤
      C * (b₀^(i/2))⁻¹ := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc₀ hq₀
  let X (n : ℕ) := Precision.Circuit.Cylinder.mean (T n) s J
    (Precision.Circuit.Cylinder.read (e.rules n) (Precision.inside hN f) i)
  let R (_ : ℕ) (x y : ℝ) := ∃ d : ℕ, ∃ R : Register Site,
    (∑ j ∈ range d, (R.stops j).card) ≤ S.card ∧
      Precision.Layer Z w d (Precision.schedule (C * (b₀^(i/2))⁻¹) ((((width m:ℝ)^M₀)⁻¹)^i)) 0 R x y
  have hR : ∀ᶠ n in atTop, ∃ x y, R n x y ∧ |X n - x| ≤ u n ∧ |y - z n| ≤ v n := by
    filter_upwards [occurs T hr i hN,hz,hp,hu,ht,he,hz₁,hd.eventually (eventually_ge_atTop i)]
      with n hn hnz hnp hnu hnt hne hn₁ hnd
    obtain ⟨W,x,y,hW,hh,hu',hv'⟩ := hn₁ hn.1
    refine ⟨x,y,⟨_,Stop.primary (single hn.1) i,(Stop.primary_count ..).trans (single_card hn.1),
      hW.from_level hH hw hZ hne h₁ ha hK' hb hM hfee hnd (fun _ h => single_other hn.1 h) hh⟩,?_,hv'⟩
    unfold X
    rw [observe (O n) J (U n) (G n) p hn.1 hN hnz hn.2 hnp hnu hnt (e.rules n) f]
    exact hu'
  obtain ⟨x,y,h₁,h₂,h₃⟩ := select_pair R X z u v hz₀ hu₀ hv₀ hR
  refine ⟨N,hN,x,y,h₁,?_,h₃⟩
  have hx := (Precision.Circuit.Cylinder.close e J hp i (Precision.inside hN f)).add h₂
  rw [zero_add] at hx
  exact hx.congr fun _ => sub_add_sub_cancel _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
