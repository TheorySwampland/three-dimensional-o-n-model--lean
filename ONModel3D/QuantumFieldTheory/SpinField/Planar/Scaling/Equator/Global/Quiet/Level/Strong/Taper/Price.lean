module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Source.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The total charge for a chord is logarithmic in its
relative width parameter, with the same power of the separation
as a single transverse test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper

open Real Set Metric
open Strong.Chord
open Hinge (wall)
open scoped ENNReal

variable {p s b t r v e a : ℝ} {z : ℂ}


open UniqueCFT.Entropy.PulseWord.Algebra (Vacuum Cyclic chargeAt join Apart)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {T d C : ℝ}

local notation "𝓜" => planeNet G.net


open Loop.Time Filter
open Corner (Circles Rotations)

variable {L Δ : ℝ} {F : ℝ → ℝ}

theorem terminal_mono (h : Terminal x 𝓜 C) (hl : C ≤ L) : Terminal x 𝓜 L :=
  fun p hp s hs t ht => (h p hp s hs t ht).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hl (by positivity)))

variable [TopologicalSpace.SeparableSpace H] {u : ℕ → ℝ} {V : Filter Light.Index}

theorem prices (q : Lower.Source G u V) (hc : Circles G)
    (hr : Rotations G ξ) (g : Vacuum G.vacuum) (hv : ∀ T, Vacuum (ξ T))
    (hn : Narrow G ξ F Δ) (he : Edge.Priced G ξ F Δ) (hΔ : Δ < 3) :
    Prices G ξ F Δ := by
  obtain ⟨L,hL,he⟩ := he 1000000 (1/100000) (by norm_num) (by norm_num) 2
  refine ⟨3+(5*10^20)*L,by positivity,fun τ hτ => ?_⟩
  have ht := tendsto_rpow_atTop (show 0 < 1/(3-Δ) from one_div_pos.mpr (sub_pos.mpr hΔ))
  have hb := (tendsto_rpow_neg_atTop hτ.1).comp ht
  filter_upwards [hn 48 τ (by norm_num) hτ 0,he τ hτ,
    ht.eventually (eventually_ge_atTop 1),hb.eventually_lt_const zero_lt_one] with T hn' he' hm hu
  intro m b
  have hm' : 1 ≤ m := hm
  have hp := zero_lt_one.trans_le hm'
  have hb' : 0 < b := Real.rpow_pos_of_pos hp _
  have hh : 1 ≤ m*b := by
    have hi := Real.one_le_rpow hm' (sub_nonneg.mpr hτ.2.le)
    rwa [sub_eq_add_neg,Real.rpow_add hp,Real.rpow_one] at hi
  have hs : Estimates (ξ T) 𝓜 48 b 1 := by simpa only [pow_zero,div_one] using hn' b le_rfl hu.le
  have hC : 0 ≤ L*(m*b)^36 := by positivity
  refine terminal_mono (terminal q hr (hv T) g (Chord.cyclic q hc) hs hC he' hb') ?_
  linarith only [one_le_pow₀ hh (n := 36)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper
end
