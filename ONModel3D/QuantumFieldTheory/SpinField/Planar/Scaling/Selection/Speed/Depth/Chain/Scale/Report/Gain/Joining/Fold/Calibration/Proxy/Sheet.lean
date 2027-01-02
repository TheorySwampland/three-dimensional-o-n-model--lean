module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Proxy.Decompose

/-! Reassemble the marked table by restoring exactly the powers of its attached component. -/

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

def sheet (m : ℕ) (Z : Tilt A) (hH : 0 ≤ H) (M : Finset Site)
    (J : Finset Site → Finset SlotIndex → ℂ → ℂ) (z : ℂ) (X : Finset Site) :=
  z^(cluster m Z hH M X).card *
    J (cluster m Z hH M X) (append ∅ 0 (residual m Z hH M X)) z

theorem evaluate (hw : W ∈ starts (grid Z.zone hH) (seedRegister m M) Z.zone)
    (ht : T ∈ packets H (outside H Z.zone (M ∪ W))) (z : ℂ) :
    sheet m Z hH M J z (W ∪ support T) = z^W.card * J W (append ∅ 0 T) z := by
  obtain ⟨hc,hr⟩ := recover hw ht
  rw [sheet,hc,hr]

theorem regular (hu : U 1 = Z.zone)
    (hd : ∀ W ∈ starts (grid Z.zone hH) (seedRegister m M) Z.zone, ∀ V,
      Prefix m H U N (M ∪ W) V → DifferentiableOn ℂ (J W V) (ball 0 s)) :
    ∀ z ∈ ball (0:ℂ) s, Local z Z.zone (sheet m Z hH M J) := by
  intro z hz X hx
  obtain ⟨W,hw,T,ht,rfl,_⟩ := decompose m hH M hx
  have hp := (initial (m := m) (H := H) (U := U) (N := N) (M := M) (W := W)
    (T := T) (by rw [hu]; exact ht)).1
  simp only [evaluate hw ht]
  exact (analyticAt_id.pow _).mul ((hd W hw _ hp).analyticOnNhd isOpen_ball z hz)

theorem real_value (hu : U 1 = Z.zone)
    (he : ∀ W ∈ starts (grid Z.zone hH) (seedRegister m M) Z.zone, ∀ V,
      Prefix m H U N (M ∪ W) V → ∀ᶠ t : ℝ in l, J W V t = y W t V)
    (hw : W ∈ starts (grid Z.zone hH) (seedRegister m M) Z.zone)
    (ht : T ∈ packets H (outside H Z.zone (M ∪ W))) :
    ∀ᶠ t : ℝ in l, sheet m Z hH M J t (W ∪ support T) = (t:ℂ)^W.card * y W t (append ∅ 0 T) := by
  have hp := (initial (m := m) (H := H) (U := U) (N := N) (M := M) (W := W)
    (T := T) (by rw [hu]; exact ht)).1
  filter_upwards [he W hw _ hp] with t ht'
  rw [evaluate hw ht,ht']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Proxy.Seed
end
