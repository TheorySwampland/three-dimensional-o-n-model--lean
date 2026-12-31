module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Bridge.Align
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Sample
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The generic scales read the same limiting value even when their first usable levels are chosen separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Bridge

open Set Metric Filter MeasureTheory
open Refined.Section (Allowed Support Bound)
open Refined.Cell (envelope)
open Refined.Dyadic (Original Spaced Small Supports cost step Decay)
open scoped ENNReal Topology Classical

variable {i j : ℂ × ℝ} {a b t s R κ u v C γ : ℝ}
    {K : Finset (ℂ × ℝ)} {n k : ℕ} {U A B E : Set ℂ}

open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Refined.Surface (State Sample)
open Refined.Reading (Ordinary)
open Refined.Boundary (multiplier)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {f g : ℕ → ℝ}
local notation "P" => placed (planeNet G.net) s

variable [TopologicalSpace.SeparableSpace H]

theorem vanishes (m : State G x s) (w : Cap.Window κ E)
    (hu : u ∈ Ioo (1:ℝ) 2) (hv : v ∈ Ioo (1:ℝ) 2)
    (hf : Surface.Sequence P x G.vacuum κ (step u) E f)
    (hg : Surface.Sequence P x G.vacuum κ (step v) E g)
    (hC : 0 < C) (hγ : 0 < γ) (hh : ∀ᶠ n in atTop,
      Bound P x G.vacuum (envelope κ) E (step u n) (step v n)
        (Dyadic.cost C γ (min (step u n) (step v n)))) :
    Tendsto (fun n => f n - g n) atTop (𝓝 0) := by
  obtain ⟨L,hL,hl⟩ := Refinement.length_exists w.circles
  have ht := (tends_min (zero_lt_one.trans hu.1) (zero_lt_one.trans hv.1)).mono_right nhdsWithin_le_nhds
  have hp := ht.rpow_const (.inr hγ.le)
  rw [Real.zero_rpow hγ.ne'] at hp
  have hb := hp.const_mul (L*multiplier 40 40*C)
  rw [mul_zero] at hb
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hb)
  filter_upwards [hf,hg,hh] with n hn hm hs
  have hu' := Dyadic.pos (zero_lt_one.trans hu.1) n
  have hv' := Dyadic.pos (zero_lt_one.trans hv.1) n
  have hs' := lt_min hu' hv'
  have hh' := (Surface.adjacent m (comparable hu hv n) (comparable hv hu n)
    (by unfold Dyadic.cost; positivity) hs hl hn hm).2
  simp only [Real.norm_eq_abs]
  refine le_of_mul_le_mul_right (hh'.trans_eq ?_) hs'
  unfold Dyadic.cost
  ring

theorem generic (m : State G x s) (hΩ : ‖G.vacuum‖ = 1) (hk : κ ∈ Ioo (1:ℝ) 2)
    (hx : ‖x‖ = 1) (ho : Ordinary P x G.vacuum κ) (hd : Dyadic.Decay P x G.vacuum)
    (w : Cap.Window κ E) (hv : v ∈ Ioo (1:ℝ) 2) (he : Cap.Select.Aligned κ v E) :
    ∀ᵐ u : ℝ, u ∈ Ioo (1:ℝ) 2 → ∀ f, Surface.Sequence P x G.vacuum κ (step u) E f →
      Tendsto f atTop (𝓝 (Surface.one P x G.vacuum κ (step v) E)) := by
  obtain ⟨K,hK,hh⟩ := he
  have hv' := zero_lt_one.trans hv.1
  obtain ⟨g,hg⟩ := Cap.sequence m hΩ hk hx ho w (Dyadic.tends hv')
  have ht := Cap.converge m w (Dyadic.budget hd hv' hk hK hh) hg
  filter_upwards [grids hv hK.1 hh] with u hu h f hf
  obtain ⟨C,γ,hC,hγ,hf'⟩ := rate hd hk hK h hv (hu h)
  simpa only [sub_add_cancel,zero_add] using (vanishes m w h hv hf hg hC hγ hf').add ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Bridge
end
