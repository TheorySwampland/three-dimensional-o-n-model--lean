module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Measure.Allowance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Measure.Pinned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Proxy.Paid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Measure.Domain
import Mathlib.Tactic.Positivity

/-! Use the actual depth boxes and one budget for every translate and every smaller disk of a pinned experiment. -/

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

variable {N₀ : ℕ} {R : ℝ} {T : ℕ → Tilt A}
    {x : ℕ → ∀ M : Finset Site, (↥M → A) → ℂ → Finset Site → ℂ}

open Real (log)

def pin_table (T : ℕ → Tilt A) (x : ℕ → ∀ M : Finset Site, (↥M → A) → ℂ → Finset Site → ℂ) :
    MarkedTable A := fun n M F => combine (T n) M F (x n M)

theorem pin_scales (T : ℕ → Tilt A)
    (x : ℕ → ∀ M : Finset Site, (↥M → A) → ℂ → Finset Site → ℂ) :
    Proxy.Scales (pin_table T x) := by
  intro N M F B ρ a t X
  simp only [pin_table,combine,Translation.Packet.scaled,Complex.ofReal_mul,Complex.ofReal_inv,mul_sum,mul_assoc]

set_option maxHeartbeats 3200000 in
theorem paid_at {l : Filter ℝ} [l.NeBot] (hL : l ≤ 𝓝[≠] 0)
    (geo : Geometry m H r u δ) (hdisk : (T N).Disk h₀ K)
    (hz : (T N).zone = box (Joining.Experiment.reach m N₀ 1))
    (hn : N ≤ N₀) (hs : s ≤ h₀) (hκ : 0 < κ) (hD₀ : 0 ≤ D₀)
    (hsmall : 2*capacity H*tariff m H C κ*s ≤ 1)
    (hd : Normalize.total (T N).zone G 0 ≠ 0)
    (hprep : ∀ t ∈ ball (0:ℂ) s, Local t (T N).zone G ∧
      ∀ g, Restores (T N).zone t G g → Prepared m H (domain m N₀) N₀ (T N) t g C D κ (log 2/4))
    (hmark : ∀ n : ℕ, 8*n ≤ N → ∀ M ⊆ Translation.window n, M.card ≤ p → ∀ w,
      (∀ z ∈ ball (0:ℂ) s, Local z (T N).zone (x N M w)) ∧
      ∀ X ⊆ (T N).zone, ∃ C : ℝ, ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖x N M w t X‖ ≤ C * ‖t‖^X.card)
    (htrial : ∀ n : ℕ, 8*n ≤ N → ∀ M ⊆ Translation.window n, M.card ≤ p →
      ∀ a, (∃ v, M ⊆ StatisticalMechanics.move v (Translation.window a)) →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ s →
      ∀ W ∈ starts (grid (T N).zone geo.positive.le) (seedRegister m M) (T N).zone, ∀ w,
      ∃ (f₀ : ℝ → Finset Site → ℂ) (y₀ : ℝ → Finset SlotIndex → ℂ),
        (∀ᶠ t : ℝ in l, Restores (T N).zone t (x N M w) (f₀ t)) ∧
        (∀ᶠ t : ℝ in l, Exact m H (domain m N₀) t N₀ (M ∪ W) (inserted (f₀ t) W) (y₀ t)) ∧
        ∀ V, Prefix m H (domain m N₀) N₀ (M ∪ W) V → ∃ J : ℂ → ℂ,
          DifferentiableOn ℂ J (ball 0 ρ) ∧ (∀ᶠ t : ℝ in l, J t = y₀ t V) ∧
          ∀ t ∈ ball (0:ℂ) ρ, Delivered m H (domain m N₀) N₀ (M ∪ W) V →
            ‖J t‖ ≤ D₀ * Translation.Packet.price (budget A m H C κ D₀ R p) ρ a *
            (κ^W.card * (‖t‖^degree V * payment C D V))) :
    Proxy.PaidAt m H (pin_table T x) (T N) G N p s (budget A m H C κ D₀ R p) (log 2/4) := by
  intro n hN M hm hp a hv F hf ρ hρ hρ'
  have hU := (domain_zero m N₀).trans hz.symm
  have ht : 0 ≤ tariff m H C κ :=
    (mul_nonneg (Real.exp_pos _).le hκ.le).trans (le_max_right ..)
  have hW := hmark n hN M hm hp
  refine ⟨domain m N₀,N₀,hn,interior geo hn,?_⟩
  exact pinned hL geo hU hdisk hρ (hρ'.trans hs) hp hf (zero_le_one.trans budget_one)
    hκ ((mul_le_mul_of_nonneg_left hρ' (by positivity)).trans hsmall)
    (budget_card hκ.le hp) budget_pins hD₀
    (fun _ ht => (hprep _ (ball_subset_ball hρ' ht)).1) hd
    (fun w _ ht => (hW w).1 _ (ball_subset_ball hρ' ht))
    (fun w => (hW w).2)
    (fun _ ht _ => (hprep _ (ball_subset_ball hρ' ht)).2) (htrial n hN M hm hp a hv ρ hρ hρ')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end
