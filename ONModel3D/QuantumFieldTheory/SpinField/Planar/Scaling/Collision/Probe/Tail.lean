module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Tail.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Row
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Box

/-! Choose the outer cutoff before the separated triple bound, and
the price parameter before the rough pair bound. Only the inner cutoff
and the comparison tolerance depend on that last bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe

open Filter
open Collision.Projection (Reading)
open Collision.Ring (link)
open scoped Topology

variable {ν : State} {z : UnitFn} {Γ : Ring.Gauge} {Δ : ℝ}

theorem tail_at (h : Ring.Control ν z Γ) (hb : Ring.BoxBound ν z Γ) (W : Peak.Windows)
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ L : ℝ, 0 < L → ∃ K : ℝ, 0 < K ∧ ∀ M : ℝ, 0 < M →
      ∃ δ ξ : ℝ, 0 < δ ∧ δ ≤ η ∧ 0 < ξ ∧ ∀ᶠ n : ℕ in Γ.net, ∀ {F H : Reading},
        PairBound W n (link ν z n) F M → Control W n (link ν z n) H η C L →
        Projection.Close W n δ ξ F H → price W n (link ν z n) η K F ≤ ε := by
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hc : 0 < C+1 := by positivity
  obtain ⟨η,hη,hout⟩ := (hpos.and (near_small_at h hb W
    (by positivity : 0 < ε/48/(C+1)))).exists
  refine ⟨η,hη,fun L hL => ?_⟩
  let K := 8 * (L+1) / (ε/2)
  have hk : 0 < K := by unfold K; positivity
  have hK : K⁻¹ * 8 * (L+1) = ε/2 := by
    have he : K * (ε/2) = 8 * (L+1) := div_mul_cancel₀ _ (half_pos hε).ne'
    rw [mul_assoc,← he,← mul_assoc,inv_mul_cancel₀ hk.ne',one_mul]
  refine ⟨K,hk,fun M hM => ?_⟩
  have hle : ∀ᶠ r : ℝ in 𝓝[>] 0, r ≤ η :=
    ((eventually_lt_nhds hη).filter_mono nhdsWithin_le_nhds).mono fun _ ht => ht.le
  obtain ⟨δ,hδ,hδη,hin⟩ := (hpos.and (hle.and (near_small_at h hb W
    (by positivity : 0 < ε/48/M)))).exists
  obtain ⟨ξ,hξ,ht⟩ := compare_at h W hδ
  refine ⟨δ,ξ,hδ,hδη,hξ,?_⟩
  filter_upwards [hout,hin,ht] with n ho hi he F H hF hH hclose
  obtain ⟨hp,hq⟩ := he hδη hclose hH
  have hnear := (hF.split_le (link_nonneg_at h.free z n) (near_mono W n hδη) hc.le hp).trans
    (add_le_add (mul_le_mul_of_nonneg_left ho hc.le) (mul_le_mul_of_nonneg_left hi hM.le))
  rw [mul_div_cancel₀ _ hc.ne',mul_div_cancel₀ _ hM.ne'] at hnear
  have hfar := hq.average_le (by positivity) (far_card_le W n η)
  unfold price
  refine (add_le_add (mul_le_mul_of_nonneg_left hnear (by norm_num : (0:ℝ) ≤ 12))
    (mul_le_mul_of_nonneg_left hfar (by positivity : 0 ≤ K⁻¹ * 8))).trans_eq ?_
  rw [hK]
  ring

theorem tail (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ)) (W : Peak.Windows)
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ L : ℝ, 0 < L → ∃ K : ℝ, 0 < K ∧ ∀ M : ℝ, 0 < M →
      ∃ δ ξ : ℝ, 0 < δ ∧ δ ≤ η ∧ 0 < ξ ∧ ∀ᶠ n : ℕ in atTop, ∀ {F H : Reading},
        PairBound W n (link ν z n) F M → Control W n (link ν z n) H η C L →
        Projection.Close W n δ ξ F H → price W n (link ν z n) η K F ≤ ε :=
  tail_at (h.control hg) (Ring.box_bound h) W hC hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe
