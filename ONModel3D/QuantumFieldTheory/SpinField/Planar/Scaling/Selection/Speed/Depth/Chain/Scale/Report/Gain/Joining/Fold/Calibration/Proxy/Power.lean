module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Proxy.Sheet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Vanishing

/-! The degree of the first delivered slot set supplies precisely the missing power of each support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Proxy.Seed

open Reference Finset Filter Metric
open Acceleration.Register
open Translation.Packet (packets mem_packets grid seedRegister remaining outside)
open Translation.Attach (starts)
open Shield.Final.Fair (SlotIndex degree append payment)
open Shield.Final.Direct (Prefix Route)
open scoped Classical Topology

variable {A : Type} [MeasurableSpace A] {Z : Tilt A}
    {m N : ℕ} {H s : ℝ} {hH : 0 ≤ H}
    {U : ℕ → Finset Site} {X M W : Finset Site} {T : Finset (Finset Site)}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {J : Finset Site → Finset SlotIndex → ℂ → ℂ}
    {y : Finset Site → ℝ → Finset SlotIndex → ℂ} {l : Filter ℝ}

theorem power (hu : U 1 = Z.zone) (hs : 0 < s)
    (hb : ∀ W ∈ starts (grid Z.zone hH) (seedRegister m M) Z.zone, ∀ V,
      Prefix m H U N (M ∪ W) V → ∃ D : ℝ, ∀ z ∈ ball (0:ℂ) s,
        ‖J W V z‖ ≤ D * ‖z‖^degree V) (hx : X ⊆ Z.zone) :
    ∃ C : ℝ, ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖sheet m Z hH M J t X‖ ≤ C * ‖t‖^X.card := by
  obtain ⟨W,hw,T,ht,rfl,hcard⟩ := decompose m hH M hx
  obtain ⟨hp,hg⟩ := initial (m := m) (H := H) (U := U) (N := N) (M := M) (W := W)
    (T := T) (by rw [hu]; exact ht)
  obtain ⟨D,hD⟩ := hb W hw _ hp
  have he : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  refine ⟨D,?_⟩
  filter_upwards [he.eventually (ball_mem_nhds _ hs)] with t h
  rw [evaluate hw ht,norm_mul,norm_pow,hcard,pow_add]
  refine (mul_le_mul_of_nonneg_left (hD _ h) (pow_nonneg (norm_nonneg _) _)).trans_eq ?_
  rw [hg,Complex.norm_real,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Proxy.Seed
end
