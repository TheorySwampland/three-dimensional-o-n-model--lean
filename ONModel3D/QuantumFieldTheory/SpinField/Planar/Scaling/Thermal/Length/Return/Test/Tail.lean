module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Tail.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Compare
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Row

/-! Fix the outer cutoff using the moving near-diagonal estimate. After
the rough bound is chosen, the same estimate at an inner cutoff leaves
only separated probes, where the common link envelope suffices. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test

open Collision Filter NonGaussian
open Harmonic.Spatial (point)
open Collision.Projection (Reading Close probeSites)
open Collision.Ring (link)
open Collision.Probe (PairBound TripleBound price compare_pair compare_triple_bound near_mono
  far_card_le)
open scoped Topology

theorem compare_at {ν : Path} {z : UnitFn} {Γ : Ring.Gauge} (h : Return.Control ν z Γ)
    (W : Peak.Windows) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ᶠ n : ℕ in Γ.net, ∀ {F H : Reading} {η C L : ℝ},
      δ ≤ η → Close W n δ ξ F H → Probe.Control W n (link (ν n) z n) H η C L →
      (∀ i ∈ probeSites W n, ∀ j ∈ probeSites W n, δ < dist (point n i) (point n j) →
        Probe.pair (link (ν n) z n i j) F i j ≤ (C+1) * (link (ν n) z n i j + 1)) ∧
      TripleBound W n F η (L+1) := by
  let B := 8 * Γ.rate δ
  let D := 2 + 4*B + B^2
  have hB : 0 < B := mul_pos (by norm_num) (Γ.pos hδ)
  have hD : 1 ≤ D := by unfold D; linarith only [hB, sq_nonneg B]
  have hp := zero_lt_one.trans_le hD
  have hinv := inv_pos.mpr hp
  have hm {t : ℝ} (ht : t ≤ D) : t * D⁻¹ ≤ 1 :=
    (mul_le_mul_of_nonneg_right ht hinv.le).trans_eq (mul_inv_cancel₀ hp.ne')
  refine ⟨D⁻¹, hinv, ?_⟩
  filter_upwards [h.edge hδ] with n hn F H η C L hη he hc
  constructor
  · intro i hi j hj hij
    have h₀ : 0 ≤ link (ν n) z n i j :=
      mul_nonneg (sq_nonneg _) ((h.free n).twoPoint_nonneg _)
    have h₁ : link (ν n) z n i j ≤ B := hn i j hij.le
    have h₂ : 2 + 4 * link (ν n) z n i j + link (ν n) z n i j ^ 2 ≤ D :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (by norm_num)))
        (pow_le_pow_left₀ h₀ h₁ 2)
    have hs := (le_abs_self _).trans ((compare_pair he hi hj hij.le h₀).trans (hm h₂))
    linarith only [hs, hc.1 i hi j hj, h₀]
  exact compare_triple_bound hη he hc.2 (by simpa only [one_mul] using hm hD)

variable {ν : Path} {z : UnitFn} {Γ : Ring.Gauge}

theorem tail_at (h : Return.Control ν z Γ) (hb : Return.BoxBound ν z Γ) (W : Peak.Windows)
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ L : ℝ, 0 < L → ∃ K : ℝ, 0 < K ∧ ∀ M : ℝ, 0 < M →
      ∃ δ ξ : ℝ, 0 < δ ∧ δ ≤ η ∧ 0 < ξ ∧ ∀ᶠ n : ℕ in Γ.net, ∀ {F H : Reading},
        PairBound W n (link (ν n) z n) F M → Probe.Control W n (link (ν n) z n) H η C L →
        Projection.Close W n δ ξ F H → price W n (link (ν n) z n) η K F ≤ ε := by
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test
