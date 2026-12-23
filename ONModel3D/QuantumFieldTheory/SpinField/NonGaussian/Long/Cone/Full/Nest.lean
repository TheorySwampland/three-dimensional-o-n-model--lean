module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Shell

/-! A sequence of shells with very different radii. A coarse shell has potential close to one on every finer shell, and a fine shell has small potential on every coarser one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory Filter
open State
open Height.Wave (Space)
open scoped Topology
variable {U ξ ξ' : Space → ℝ} {r s t ε C δ : ℝ} {y : Space}

/-- The finer shell ξ' against the coarser shell ξ. -/
def Finer (U : Space → ℝ) (δ : ℝ) (ξ ξ' : Space → ℝ) : Prop :=
  (∀ y, ξ' y ≠ 0 → |pot U ξ y - 1| ≤ δ) ∧ ∀ y, ξ y ≠ 0 → pot U ξ' y ≤ δ

theorem Ring.mono (h : Ring U C r ξ) (hs : r ≤ s) : Ring U C s ξ :=
  ⟨h.window.widen hs,h.hollow,h.one,h.cap⟩

theorem Core.ring_mass (h : Core U) (hξ : Ring U C r ξ) {K : ℝ} (hK : 0 < K)
    (hU : ∀ x, x ≠ 0 → ‖x‖ ≤ r → K ≤ U x) : ∫ x, ξ x ≤ 1/K := by
  rw [le_div_iff₀' hK,← integral_const_mul,← hξ.one,pot]
  refine integral_mono_ae (hξ.window.integrable.const_mul K) (h.integrand hξ.window 0)
    (off_zero.mono fun x hx => ?_)
  change K * ξ x ≤ U (0-x) * ξ x
  rw [zero_sub,h.even]
  by_cases hr : r < ‖x‖
  · rw [hξ.window.outside x hr,mul_zero,mul_zero]
  · exact mul_le_mul_of_nonneg_right (hU x hx (not_lt.mp hr)) (hξ.window.nonneg x)

theorem Core.refine (h : Core U) (hξ : Ring U C r ξ) (hδ : 0 < δ) :
    ∃ s : ℝ, 0 < s ∧ ∀ ξ', Ring U C s ξ' → Finer U δ ξ ξ' := by
  have hc := (h.pot_continuous hξ.window).tendsto 0
  rw [hξ.one,Metric.tendsto_nhds_nhds] at hc
  obtain ⟨a,ha,hc⟩ := hc δ hδ
  obtain ⟨ρ,hρ,hh⟩ := hξ.hollow
  have hm := h.pos _ (mark_ne (half_pos hρ))
  obtain ⟨b,hb,hU⟩ := h.blow (U (mark (ρ/2))/δ)
  have hs : 0 < min (a/2) (min (ρ/2) b) := by positivity
  refine ⟨min (a/2) (min (ρ/2) b),hs,fun ξ' hξ' => ⟨fun y hy => ?_,fun y hy => ?_⟩⟩
  · have hn : ‖y‖ ≤ min (a/2) (min (ρ/2) b) := by
      by_contra! hn
      exact hy (hξ'.window.outside y hn)
    have := hc (x := y) (by rw [dist_zero_right]; linarith [min_le_left (a/2) (min (ρ/2) b)])
    rw [Real.dist_eq] at this
    exact this.le
  · have hn : ρ < ‖y‖ := by
      by_contra! hn
      exact hy (hh y hn)
    have h₁ := h.pot_far (hξ'.window.widen ((min_le_right ..).trans (min_le_left ..)))
      (half_pos hρ) (show ρ/2+ρ/2 ≤ ‖y‖ by linarith)
    have h₂ := h.ring_mass hξ' (div_pos hm hδ) fun x hx hr =>
      hU x hx (hr.trans ((min_le_right ..).trans (min_le_right ..)))
    refine h₁.trans ((mul_le_mul_of_nonneg_left h₂ hm.le).trans_eq ?_)
    field_simp

theorem Core.nest (h : Core U) : ∃ C : ℝ, 1 ≤ C ∧ ∀ ε δ : ℝ, 0 < ε → 0 < δ →
    ∃ ξ : ℕ → Space → ℝ, (∀ n, Ring U C ε (ξ n)) ∧ ∀ i j, i < j → Finer U δ (ξ i) (ξ j) := by
  obtain ⟨C,hC,hr⟩ := h.rings
  refine ⟨C,hC,fun ε δ hε hδ => exists_seq_of_forall_finset_exists (Ring U C ε) (Finer U δ) fun s hs => ?_⟩
  classical
  obtain ⟨t,ht,hh⟩ : ∃ t : ℝ, 0 < t ∧ ∀ ξ ∈ s, ∀ ξ', Ring U C t ξ' → Finer U δ ξ ξ' := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,one_pos,by simp⟩
    | insert ξ s _ ih =>
      obtain ⟨t,ht,hh⟩ := ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
      obtain ⟨u,hu,hk⟩ := h.refine (hs ξ (Finset.mem_insert_self ..)) hδ
      refine ⟨min t u,lt_min ht hu,fun x hx ξ' hξ' => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hk ξ' (hξ'.mono (min_le_right ..))
      · exact hh x hx ξ' (hξ'.mono (min_le_left ..))
  obtain ⟨ξ,hξ⟩ := hr (min ε t) (lt_min hε ht)
  exact ⟨ξ,hξ.mono (min_le_left ..),fun x hx => hh x hx ξ (hξ.mono (min_le_right ..))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end
