module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Proxy.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Disk.Retained
import Mathlib.Tactic.Positivity

/-! Use the common active supports to compare the two selected coefficients appearing in the quotient cuts. -/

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

variable {Z' : Tilt A} {N' K i : ℕ} {E : ℝ}
open Packet (inside contains central scaled envelope)
open History (retain loss loss_one Close)

theorem Ratio.zone (h : Ratio m H U N Z M G L s B c) (hs : 0 < s) :
    U 1 = Z.zone := by
  have ha : ∀ᶠ t : ℂ in 𝓝[≠] 0, t ∈ ball (0:ℂ) s :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hs)
  have hb : ∀ᶠ t : ℂ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t,ht,h₀⟩ := (ha.and hb).exists
  obtain ⟨_,_,_,_,_,_,_,_,hb,_⟩ := h.paid t ht h₀
  exact hb.plain.start

set_option maxHeartbeats 2400000 in
theorem Ratio.estimate {U' : ℕ → Finset Site} {G' L' : ℂ → Finset Site → ℂ}
    (h : Ratio m H U j Z M G L s B c)
    (h' : Ratio m H U' N' Z' M G' L' s B c)
    (g : Geometry m H r u δ) (hs : 0 < s)
    (hi : i ≤ k) (hE : 0 ≤ E)
    (he : Close (Packet.central m N 1) E (coefficient L i) (coefficient L' i) i)
    (hK : Packet.Count H p k K) (hm : M ⊆ Translation.window n) (hp : M.card ≤ p)
    (h₀ : Packet.extent m H k n ≤ Packet.central m N 1)
    (hU : Packet.Guard m H N k (envelope m H k n) U 1 (ℓ/4))
    (hU' : Packet.Guard m H N k (envelope m H k n) U' 1 (ℓ/4))
    (hz : Packet.contains (U 1) (Packet.extent m H k n))
    (hz' : Packet.contains (U' 1) (Packet.extent m H k n)) :
    |jet (Direct.selected m H g.positive.le U ℓ Z M L) i -
      jet (Direct.selected m H g.positive.le U' ℓ Z' M L') i| ≤
      K * (loss m H (p+k) k ^ (ℓ/4) * E) := by
  have hu := h.zone hs
  have hu' := h'.zone hs
  rw [hu] at hz
  rw [hu'] at hz'
  obtain ⟨hb,h₁,h₂⟩ := Packet.envelope_bounds g k n
  have h₃ := History.twice g (le_trans (by positivity) hb) k
  rw [jet,jet,(h.selected g (mem_ball_self hs) ℓ i).at_zero rfl,
    (h'.selected g (mem_ball_self hs) ℓ i).at_zero rfl,← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  exact History.retained_error g hi hE he
    (fun X hx => h.order X hx i) (fun X hx => h'.order X hx i)
    (fun _ hx => h₂ _ (hm hx)) hp h₁ (h₃.trans h₀) hu hu' hU hU'
    (fun _ hx => hz _ (hx.trans h₃)) (fun _ hx => hz' _ (hx.trans h₃)) hK

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Proxy
end
