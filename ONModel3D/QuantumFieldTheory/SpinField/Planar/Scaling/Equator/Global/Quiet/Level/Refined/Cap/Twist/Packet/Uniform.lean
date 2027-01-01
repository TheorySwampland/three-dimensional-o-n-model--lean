module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Packet.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Log.Depth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single constant and a fixed small-scale threshold apply to
every circular charge of the prescribed support count. All growth
comes from the number of packets and one logarithmic factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Packet

open Set Metric
open Refined.Piece (charge Edge edge)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {s w t a r R : ℝ} {p c z y : ℂ} {N S T : Set ℂ}
    {K L : Finset (ℂ × ℝ)} {i j : ℂ × ℝ} {m n : ℕ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}

open Refined.Clearance (Family Fine)
open Refined.Piece (Price amount)
open Read.Dyadic (Detects)
open Filter
open scoped Topology

variable {V : VonNeumannAlgebra H} {Y : H →L[ℂ] H} {C d : ℝ}

theorem estimate (h : Grid p c w s) (hC : 0 ≤ C) :
    (count w s:ℝ)^2 * amount C s ≤ (2001^2 * C * 12^30) * (w/s)^2 * Log.loss s 30 := by
  have h₁ := pow_le_pow_left₀ (Nat.cast_nonneg _) h.length 2
  have h₂ : 1+|Real.log (s^12)| ≤ 12*(1+|Real.log s|) := by
    rw [Real.log_pow,abs_mul,Nat.cast_ofNat,abs_of_pos (by norm_num : (0:ℝ) < 12)]
    linarith
  refine (mul_le_mul h₁ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h₂ 30) hC) (by positivity)
    (sq_nonneg _)).trans_eq ?_
  rw [Log.loss,mul_pow,mul_pow]
  ring

variable [TopologicalSpace.SeparableSpace H]

theorem uniform (hm : Seamless M) (h : Detects M Ω) (m : ℕ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ {s w : ℝ} {p : ℂ} {K : Finset (ℂ × ℝ)} {N S T : Set ℂ} {V : VonNeumannAlgebra H},
      s ∈ Ioo (0:ℝ) ε → s ≤ w → w ≤ 1 → ‖p‖ ≤ 2 →
      Family K s 20 m → (∀ i ∈ K, i.2 ≤ 4) → Shape K s N S T →
      (∀ z ∈ S, dist z p ≤ w) → (∀ z ∈ S, ‖z‖ ≤ 2) →
      (∀ z ∈ S, M (ball z (100*s)) ≤ V) →
      Blend.Growth V Ω (M N) (M T) (M S) (C * (w/s)^2 * Log.loss s 30) 30 := by
  obtain ⟨ε,hε,hf⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (Clearance.eventually_fine (m+4) (by norm_num : (1:ℝ) ≤ 20))
  obtain ⟨C,hC,hp⟩ := Piece.price h (m+4)
  refine ⟨ε,2001^2*C*12^30,hε,by positivity,?_⟩
  intro s w p K N S T V hs hw hl hx g ho hk hh hb ha
  have h₁ := price hk hm (hf hs) g ho hx ha hh hb hw hl hp hC.le
  have h₂ := estimate (show Grid p east w s from ⟨hx,east_norm,(hf hs).small,hs.1,hw,hl⟩)
    hC.le
  intro d hd Y hy hn hz
  exact (h₁ d hd Y hy hn hz).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right h₂ (by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Packet
end
