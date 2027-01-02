module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Proxy.Paid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Proxy.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Count
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recover a rate at every fixed Taylor order from the two central quotient cuts with their common minimal support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Proxy

open Reference Finset Filter Metric
open Acceleration.Register
open Packet (capacity grid seedRegister)
open Reflect.Readout (Reads)
open Normalize (Represents Restores numerator)
open Real (exp)
open scoped Classical Topology

variable {m j n N k p ℓ a : ℕ} {H r u δ s B c v κ C y ρ : ℝ} {t : ℂ}
    {U : ℕ → Finset Site} {M W : Finset Site} {w : ℕ → Finset Site → ℂ}
    {A : Type} [MeasurableSpace A]
    {Z : Tilt A} {g f : Finset Site → ℂ} {F : Test A}
    {G L : ℂ → Finset Site → ℂ}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Normalize (total total_regular)

open Translation.Packet (scaled)
variable {T : ℕ → Tilt A} {x : MarkedTable A}
    {D : ℕ → ℂ → Finset Site → ℂ} {i K N' : ℕ} {γ E : ℝ}

open History (retain loss loss_one Close)
open Translation.Packet (envelope)

set_option maxHeartbeats 3000000 in
theorem Funded.close (h : Funded m H x T D s) (g : Geometry m H r u δ)
    (hA : Aligned m x) (hs : 0 < s) (hx : Scales x) :
    ∀ p k : ℕ, ∃ C c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ n, 8*n ≤ N →
      ∀ l ≥ N, ∀ i ≤ k, ∀ {f : Test A}, Fits (Translation.window n) p i f →
        |jet (reading T D x N f) i - jet (reading T D x l f) i| ≤ C*exp (-c*N) := by
  intro p k
  obtain ⟨B,c,hB,hc,hc',he⟩ := h p
  obtain ⟨C,d,hC,hD,hv⟩ := hA p k
  obtain ⟨q,γ,hq⟩ := Packet.pick_cutoff (loss m H (p+k) k) hD hc
  obtain ⟨ρ,hρ,hρ',_,hb⟩ := cut_radius hs hB hq.rate
  obtain ⟨R,hR,hR',h₁,h₂⟩ := cut_radius hρ hB hc
  obtain ⟨K,hK⟩ := Attach.initial_count (capacity H) p k
  have hE : 0 ≤ K*C := mul_nonneg (Nat.cast_nonneg _) hC.le
  refine ⟨2*(B/R^k)+K*C,γ/2,half_pos hq.rate,?_⟩
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp he
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop q,hv,Packet.space_eventually g k]
    with N hN hl hA hh n hn l hℓ i hi f hf
  obtain ⟨V,hV,hp,hVf⟩ := hf
  let M := least f
  have hm : M ⊆ Translation.window n := (least_subset hVf).trans hV
  have hf : Reads M f := least_reads hVf
  have hmp : M.card ≤ p := (card_le_card (least_subset hVf)).trans (by omega)
  have hsp := hh n hn (N/q) (Nat.div_le_self ..)
  have hρs := hρ'.le
  obtain ⟨U,d₁,hd₁,hu,ht₁⟩ :=
    h₀ N hN n hn M hm hmp n (centered n hm) f hf ρ hρ hρs
  obtain ⟨U',d₂,hd₂,hu',ht₂⟩ :=
    h₀ l (hN.trans hℓ) n (hn.trans hℓ) M hm hmp n (centered n hm) f hf ρ hρ hρs
  obtain ⟨hU,hz⟩ := hsp.2 N le_rfl U hu
  obtain ⟨hU',hz'⟩ := hsp.2 l hℓ U' hu'
  have hs' := Packet.scaled_reads (zero_le_one.trans hB) hρ.le n hf
  have hr := ht₁.regular g hc.le
  have hr' := ht₂.regular g hc.le
  have hy := ht₁.cut g hρ hc.le hc' (zero_le_one.trans hB) ((Nat.div_le_self N q).trans hd₁)
  have hy' := ht₂.cut g hρ hc.le hc' (zero_le_one.trans hB)
    ((Nat.div_le_self N q).trans (hℓ.trans hd₂))
  refine hx.recover_error hq.rate hb (by positivity : 0 ≤ 2*(B/R^k)+K*C)
    (by have := hq.count; omega : n+1 ≤ N) ?_
  refine hq.compare (loss_one ..) hl hB hc hE hr hr' hy hy' hR hR' h₁ h₂ hi ?_
  have H₀ := hA l hℓ n hn M hm hmp _ hs'
  refine (ht₁.estimate ht₂ g hρ hi (by positivity : 0 ≤ C*exp (-d*N))
    (fun X hX he => H₀ X (hX.trans hi) he i hi) hK hm hmp hsp.1 hU hU' hz hz').trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Proxy
end
