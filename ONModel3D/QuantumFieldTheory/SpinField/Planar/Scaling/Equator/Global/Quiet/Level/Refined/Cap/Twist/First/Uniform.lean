module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.First.Boxes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single threshold handles every first-grid strip cut. Two
sets require supports, using at most nine original and twenty-four
grid circles. The count is independent of the mesh size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.First

open Set Metric
open Refined.Piece (Edge edge amount Price)
open Refined.Clearance (Family Fine)
open Cap.Twist.Packet (east north supports Grid Shape)
open UniqueCFT.Entropy.PulseWord.Algebra hiding Cyclic
open scoped ENNReal

variable {s w r A C : ℝ} {p c z : ℂ} {N S T O : Set ℂ}
    {K L : Finset (ℂ × ℝ)} {i j : ℂ × ℝ} {m n : ℕ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω x : H} {B : VonNeumannAlgebra H}

open scoped Topology

def amount₀ (C w s : ℝ) := C * (w/s)^2 * Log.loss s 30

def Uniform (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (ε C : ℝ) :=
  ∀ {s w : ℝ} {p : ℂ} {K : Finset (ℂ × ℝ)} {N S T : Set ℂ} {B : VonNeumannAlgebra H},
    s ∈ Ioo (0:ℝ) ε → s ≤ w → w ≤ 1 → ‖p‖ ≤ 1 →
    Family K s 20 33 → (∀ i ∈ K, ‖i.1‖ ≤ 6) → Shape K s N S T →
    S ⊆ closedBall p w → (∀ z ∈ S, M (ball z (100*s)) ≤ B) →
    Blend.Growth B Ω (M N) (M T) (M S) (amount₀ C w s) 30

theorem uniform [TopologicalSpace.SeparableSpace H]
    (hm : Seamless M) (h : Read.Dyadic.Detects M Ω) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ Uniform M Ω ε C := by
  obtain ⟨ε,hε,hf⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (Clearance.eventually_fine (33+4) (by norm_num : (1:ℝ) ≤ 20))
  obtain ⟨C,hC,hp⟩ := Piece.price h (33+4)
  refine ⟨ε,2001^2*C*12^30,hε,by positivity,?_⟩
  intro s w p K N S T B hs hw hl hx g ho hk hh ha
  have hp' := hx.trans one_le_two
  have hb (z : ℂ) (hz : z ∈ S) : ‖z‖ ≤ 2 := by
    have ht := dist_triangle z p 0
    rw [dist_zero_right,dist_zero_right] at ht
    linarith only [ht,hx,hl,mem_closedBall.mp (hh hz)]
  have h₁ := price hk hm (hf hs) g ho hp' ha
    (fun _ hz => (mem_closedBall.mp (hh hz))) hb hw hl hp hC.le
  have h₂ := Packet.estimate (show Grid p east w s from
    ⟨hp',Packet.east_norm,(hf hs).small,hs.1,hw,hl⟩) hC.le
  intro d hd Y hy hn hz
  exact (h₁ d hd Y hy hn hz).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right h₂ (by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.First
end
