module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rail.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Packet.Uniform
import Mathlib.Tactic.Linarith

/-! Retain the numerical constant in the mutual information estimate. Reflection in one circle leaves this constant unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Head

open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Read.Cut (outer)
open Refined.Blend (Growth)
open scoped Topology ENNReal Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Ω x y : H} {P Q R X L B : VonNeumannAlgebra H}
    {M : Set ℂ → VonNeumannAlgebra H} {p c : ℂ} {s t a b r i o d C ε : ℝ}

local notation "M₀" => planeNet G.net
local notation "W" => placed (planeNet G.net) s

def Price (L : VonNeumannAlgebra H) (Ω : H) (X P : VonNeumannAlgebra H) (C : ℝ) : Prop :=
  ∀ s : ℝ, 1 ≤ s → ∀ Y ∈ L.commutant, ‖Y‖ ≤ Real.exp s →
    ‖Y Ω‖ = 1 → FiniteInfo (Y Ω) X P → mutualInfo (Y Ω) X P ≤ C * s^30

theorem Price.mono (h : Price L Ω X P C) (hl : L ≤ B) : Price B Ω X P C :=
  fun u hu Y hy => h u hu Y (anti hl hy)

theorem Price.bound (h : Price L Ω X P C) (hc : C ≤ d) : Price L Ω X P d :=
  fun u hu Y hy hn hx hi => (h u hu Y hy hn hx hi).trans
    (mul_le_mul_of_nonneg_right hc (pow_nonneg (zero_le_one.trans hu) _))

open MeasureTheory

theorem reflect (J : Conjugation H) (hf : J.act Ω = Ω)
    (h : Price (J.image L) Ω (J.image X) (J.image P) C) : Price L Ω X P C := by
  intro u hu Y hy hn hx hi
  have hg : J.push Y ∈ (J.image L).commutant := by
    rw [← J.image_commutant]
    exact J.push_mem_image hy
  have he : J.push Y Ω = J.act (Y Ω) := by rw [J.push_apply,hf]
  have hz : ‖J.push Y Ω‖ = 1 := by rw [he,J.act.norm_map,hx]
  have hm : FiniteInfo (J.push Y Ω) (J.image X) (J.image P) := by
    rw [he]
    refine Integrable.congr hi ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact congrArg (fun z => z - 1/(1+t)) (J.resolvent_eq hx X P ht).symm
  have hk := h u hu _ hg ((J.push_norm_le _).trans hn) hz hm
  rwa [he,J.mutual_eq hx] at hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Head
end
