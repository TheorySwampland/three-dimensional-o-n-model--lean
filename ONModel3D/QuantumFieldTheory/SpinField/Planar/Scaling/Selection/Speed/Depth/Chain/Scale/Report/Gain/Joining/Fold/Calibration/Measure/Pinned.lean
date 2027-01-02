module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Measure.Observed

/-! Continue the actual pinned trials before applying their common scalar normalization to a scaled sparse test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct

open Reference Finset Filter Metric
open Acceleration.Register
open Packet (capacity grid seedRegister)
open Reflect.Readout (Reads)
open Normalize (Represents Restores numerator)
open Real (exp)
open scoped Classical Topology

variable {m j n N k p ℓ a : ℕ} {H r u δ s B c v κ C y ρ : ℝ} {t : ℂ}
    {U : ℕ → Finset Site} {M W : Finset Site} {w : ℕ → Finset Site → ℂ}
    {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    {Z : Tilt A} {g f : Finset Site → ℂ} {F : Test A}
    {G L : ℂ → Finset Site → ℂ}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Shield.Final.Fair (degree payment)
open Shield.Final.Direct (Exact Delivered physical_bill)
open Attach (starts)
open Normalize (strip)
variable {D C₀ : ℝ} {G₀ : ℂ → Finset Site → ℂ} {α₀ : ℝ → ℂ}

open Shield.Final.Direct (combine_restored Prefix)
open Shield.Final.Fair (SlotIndex)
open Monomial (combine conditioned)
open Packet (scaled price)
variable {L₀ : (↥M → A) → ℂ → Finset Site → ℂ}
    {D₀ k₀ K h₀ : ℝ}

set_option maxHeartbeats 2200000 in
theorem pinned {l : Filter ℝ} [l.NeBot] (hL : l ≤ 𝓝[≠] 0)
    (geo : Geometry m H r u δ) (hU : U 1 = Z.zone)
    (hdisk : Z.Disk h₀ K) (hs : 0 < s) (hs' : s ≤ h₀)
    (hp : M.card ≤ p) (hf : Reads M F)
    (hB : 0 ≤ B) (hκ : 0 < κ)
    (hsmall : 2*capacity H*tariff m H C κ*s ≤ 1)
    (hb : 2*capacity H*tariff m H C κ*M.card ≤ B)
    (hB₀ : 4 * (pinCount A p * D₀) ≤ B) (hD₀ : 0 ≤ D₀)
    (hd : ∀ z ∈ ball (0:ℂ) s, Local z Z.zone G)
    (hz : Normalize.total Z.zone G 0 ≠ 0)
    (ha : ∀ w, ∀ z ∈ ball (0:ℂ) s, Local z Z.zone (L₀ w))
    (ho : ∀ w, ∀ X ⊆ Z.zone, ∃ C : ℝ,
      ∀ᶠ x : ℝ in 𝓝[≠] 0, ‖L₀ w x X‖ ≤ C * ‖x‖^X.card)
    (hprep : ∀ t ∈ ball (0:ℂ) s, t ≠ 0 → ∀ g, Restores Z.zone t G g →
      Prepared m H U N Z t g C D κ c)
    (htrial : ∀ W ∈ starts (grid Z.zone geo.positive.le) (seedRegister m M) Z.zone, ∀ w,
      ∃ (f₀ : ℝ → Finset Site → ℂ) (y₀ : ℝ → Finset SlotIndex → ℂ),
        (∀ᶠ t : ℝ in l, Restores Z.zone t (L₀ w) (f₀ t)) ∧
        (∀ᶠ t : ℝ in l, Exact m H U t N (M ∪ W) (inserted (f₀ t) W) (y₀ t)) ∧
        ∀ V, Prefix m H U N (M ∪ W) V → ∃ J : ℂ → ℂ,
          DifferentiableOn ℂ J (ball 0 s) ∧ (∀ᶠ t : ℝ in l, J t = y₀ t V) ∧
          ∀ t ∈ ball (0:ℂ) s, Delivered m H U N (M ∪ W) V → ‖J t‖ ≤ D₀ * Translation.Packet.price B s a *
            (κ^W.card * (‖t‖^degree V * payment C D V))) :
    Proxy.Ratio m H U N Z M G
      (combine Z M (Translation.Packet.scaled B s a F) L₀) s B c := by
  refine observed geo hU hdisk hs hs' hp hf hB hκ hsmall hb hB₀ hD₀ hd hz ha ho hprep ?_
  intro t ht _ W hW w
  obtain ⟨f₀,y₀,hf₀,hreal,hcomplex⟩ := htrial W hW w
  have hw : W ⊆ U 1 := by rw [hU]; exact mem_powerset.mp (mem_filter.mp hW).1
  obtain ⟨J,hJ,hpay⟩ := continue_marked (P := fun V t J => Delivered m H U N (M ∪ W) V →
      ‖J‖ ≤ D₀ * Translation.Packet.price B s a *
      (κ^W.card * (‖t‖^degree V * payment C D V)))
    hL geo hs hw (by rw [hU]; exact ha w) (by rw [hU]; exact ho w)
    (by rw [hU]; exact hf₀) hreal hcomplex ht
  exact ⟨J,hJ,fun V hv => hpay V hv hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end
