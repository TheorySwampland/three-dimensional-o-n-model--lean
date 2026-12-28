module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Apron.Cost
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! # Information of a quadratic apron at a fixed straight edge

At each dyadic width the graph has one central jump and two
horizontal margins. Stop as soon as the width reaches the lattice
threshold. The cubic area bound pays for the remaining strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Apron

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

variable {N L a c u : ℝ} {J Y : Set ℂ}

variable {C D : ℝ}

theorem bound_of_board (hs : Submodular S) (he : ExteriorMonotone S) (hb : SiteBound S b)
    (hC : 0 < C) (hD : 0 < D)
    (h : ∀ a c : ℝ, 0 < a → a/N ≤ 1/1024 → D ≤ 3*a/8 → c ∈ Icc 0 (4*gap N a) →
      (board N a c).reading S ≤ C * (128 * (a/N)))
    (hN : 0 < N) (ha : 0 < a) (hl : a/N ≤ 1/1024) (hf : Fit N a c J Y) :
    charge S (W N a) J Y ≤ (256*C + 1440*b*D^2) * (a/N) := by
  have ht : Tendsto (fun n : ℕ => a*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).const_mul a
  obtain ⟨n,hn⟩ := (ht.eventually_le_const (by positivity : 0 < 3*D)).exists
  clear ht
  have hb' : 0 ≤ b := (abs_nonneg _).trans (hb 0 ∅)
  have endgame {a c : ℝ} {J : Set ℂ} (h₁ : 0 < a) (h₂ : Fit N a c J Y)
      (h₃ : a ≤ 3*D) : charge S (W N a) J Y ≤ (256*C + 1440*b*D^2) * (a/N) := by
    rw [add_mul]
    exact (terminal h₂ hb hN h₁ h₃).trans (le_add_of_nonneg_left (by positivity))
  induction n generalizing a c J with
  | zero => exact endgame ha hf (by simpa using hn)
  | succ n ih =>
    rcases le_or_gt a (3*D) with h'|h'
    · exact endgame ha hf h'
    have hl' := (div_le_div_of_nonneg_right (half_le_self ha.le) hN.le).trans hl
    have ht' : a/2 * (1/2:ℝ)^n ≤ 3*D := by
      rw [pow_succ] at hn
      linarith only [hn]
    have h₁ := ih (half_pos ha) hl' (hf.next hN ha) ht'
    have h₂ := h a c ha hl (by linarith only [h',hD]) hf.height
    refine (hf.step hs he hN ha hl).trans ((add_le_add h₂ h₁).trans ?_)
    rw [div_right_comm a 2 N]
    linarith only [show 0 ≤ b*D^2*(a/N) by positivity]

theorem bound (hs : Submodular S) (he : ExteriorMonotone S) (hb : SiteBound S b)
    (hC : 0 < C) (hD : 0 < D)
    (h : ∀ (F : Frame) (a : ℝ), F.Regular a → D ≤ F.R → F.reading S ≤ C*a)
    {r₁ r₂ : ℝ} (hN : 0 < N) (hL : 0 < L) (hl : L/N ≤ 1/1024)
    (hr₁ : N ≤ r₁) (hr₂ : N ≤ r₂) :
    charge S (W N L) (tube' r₁ L) (tube' r₂ L \ tube' r₁ L) ≤
      (256*C + 1440*b*D^2) * (L/N) := by
  refine bound_of_board hs he hb hC hD ?_ hN hL hl (initial hN hL hl hr₁ hr₂)
  exact fun _ _ ha hu hd hc => h _ _ (board_regular hN ha hu hc) hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Apron
end
