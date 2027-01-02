module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Measure.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.CombineOrder

/-! Reconstruct the analytic numerator on the common disk from the pinned experiments. -/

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

set_option maxHeartbeats 2000000 in
theorem observed (geo : Geometry m H r u δ) (hU : U 1 = Z.zone)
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
    (hfinal : ∀ t ∈ ball (0:ℂ) s, t ≠ 0 →
      ∀ W ∈ starts (grid Z.zone geo.positive.le) (seedRegister m M) Z.zone,
      ∀ w, ∃ J, Exact m H U t N (M ∪ W) (inserted (strip (L₀ w) t) W) J ∧
        ∀ V, Delivered m H U N (M ∪ W) V →
          ‖J V‖ ≤ D₀ * Translation.Packet.price B s a * (κ^W.card * (‖t‖^degree V * payment C D V))) :
    Proxy.Ratio m H U N Z M G
      (combine Z M (Translation.Packet.scaled B s a F) L₀) s B c := by
  refine certified geo hB hκ hsmall hb hd hz
    (fun _ ht => Monomial.combine_regular Z hdisk (ball_subset_ball hs' ht)
      (fun w => ha w _ ht)) ?_ hprep ?_
  · intro X hX i hi
    refine Monomial.combine_order Z hdisk (fun w => ha w _ (mem_ball_self hs) X hX) ?_ hi
    intro w j hj
    obtain ⟨C,hC⟩ := ho w X hX
    exact Normalize.silent_coeff (ha w _ (mem_ball_self hs) X hX) hC hj
  intro t ht ht₀ W hW
  have hw : W ⊆ U 1 := by rw [hU]; exact mem_powerset.mp (mem_filter.mp hW).1
  refine combined hdisk (ball_subset_ball hs' ht) hp hf hw ht₀ hκ.le hB₀ hD₀ ?_
    (hfinal t ht ht₀ W hW)
  intro w
  rw [hU]
  exact strip_restores hs (ha w) (ho w) t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end
