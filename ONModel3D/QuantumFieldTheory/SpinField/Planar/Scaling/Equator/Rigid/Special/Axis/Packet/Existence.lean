module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip.Flow
import Mathlib.Tactic.Linarith

/-! For every compact smooth profile, the measured strip trials exist
for all sufficiently distant tips with a common upper bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet

open Filter MeasureTheory Complex Set Spectral
open scoped ContDiff Topology

variable {g : ℝ → ℝ} {q : ℝ} {z : ℂ}

open Tip (skew center offset zoom shift bend logRate)
open UniqueCFT.Modular.Borchers
open scoped Real

variable {σ : Measure ℝ} {C : ℝ}

theorem room (hc : HasCompactSupport g) : ∃ R > (0:ℝ), ∀ x, R ≤ |x| → g x = 0 := by
  obtain ⟨r,h⟩ := hc.isCompact.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun x : ℝ => x) (tsupport g))
  refine ⟨|r| + 1,by positivity,fun x hx => image_eq_zero_of_notMem_tsupport ?_⟩
  intro hs
  have hu : |x| ≤ r := h x hs
  linarith only [hu,hx,le_abs_self r]

theorem exists_curve (hq : 0 < q) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (h : σ ≤ ENNReal.ofReal C • weight q) :
    ∃ R > (0:ℝ), ∃ τ > (0:ℝ), ∃ K ≥ (0:ℝ), ∀ a b : ℝ, R < a → R < b →
      ∃ X : ℂ → Lp ℂ 2 σ, Half.Bounded X ∧ (∀ z ∈ strip, ‖X z‖ ^ 2 ≤ K) ∧
        (∀ t : ℝ, X t = transfer q h (trajectory q g (shift a b t) (bend a b t) (logRate a b t))) ∧
        ∀ t : ℝ,
          let u := -Real.exp t
          a*u+b ≠ 0 → |skew a b u| < τ →
          ‖X (t + π*I)‖ ^ 2 = cost q h g (skew a b u) (zoom a b u) := by
  obtain ⟨r,hr,hs⟩ := room hc
  obtain ⟨d,hd,hd'⟩ := jet_apply hq hg hc
  obtain ⟨s,hs',B,hB,hb⟩ := jet_profile hq hg hc
  let τ := min d (min s (4*r)⁻¹)
  have hτ : 0 < τ := by unfold τ; positivity
  have ht : τ ≤ d := min_le_left ..
  have hu : τ ≤ (4*r)⁻¹ := (min_le_right ..).trans (min_le_right ..)
  refine ⟨max (4*r) τ⁻¹,by positivity,τ,hτ,(‖transfer q h‖ * B)^2,sq_nonneg _,
    fun a b ha hb' => ?_⟩
  obtain ⟨ha₀,ha₁⟩ := max_lt_iff.mp ha
  obtain ⟨hb₀,hb₁⟩ := max_lt_iff.mp hb'
  have hao : 0 < a := by linarith only [hr,ha₀]
  have hbo : 0 < b := by linarith only [hr,hb₀]
  have hai := (inv_lt_comm₀ hao hτ).mpr ha₁
  have hbi := (inv_lt_comm₀ hbo hτ).mpr hb₁
  obtain ⟨T,ht',hT⟩ := Plane.transport hq (add_pos hao hbo)
  have h' := start_smooth q a hr hb₀ hs hg
  have hc' := start_compact q a hr hb₀ hs
  have hp := start_positive q hr ha₀ hb₀ hs
  let X := curve q a b hao hbo T (start q a b g)
  refine ⟨fun z => transfer q h (X z),
    map_bounded _ (curve_bounded hq hao hbo h' hc' hp T),?_,?_,?_⟩
  · intro z hz
    have hi : |-1/b| < τ := by rw [abs_div,abs_neg,abs_one,abs_of_pos hbo,one_div]; exact hbi
    have hx := hi.trans_le ((min_le_right d _).trans (min_le_left _ _))
    have hv := (hb 0 0 (by simp) _ hx 0).2.1
    rw [← start_norm hq hr ha₀ hb₀ hs hg (hd' _ (hi.trans_le ht))] at hv
    exact pow_le_pow_left₀ (norm_nonneg _) ((transfer q h).le_opNorm (X z) |>.trans
      (mul_le_mul_of_nonneg_left ((curve_le hq hao hbo h' hc' hp ht' hz).trans hv)
        (norm_nonneg _))) 2
  · intro t
    have hi := (Tip.bottom hao hbo (Real.exp_pos t)).trans_lt (max_lt hai hbi)
    exact congrArg (transfer q h) (lower hq hao hbo hr ha₀ hb₀ hs hg hT t
      (hi.le.trans hu) (hd' _ (hi.trans_le ht)))
  intro t u hn hi
  have hz : Complex.exp ((t:ℂ)+π*I) = (u:ℂ) := by
    rw [Complex.exp_add,Complex.exp_pi_mul_I,← ofReal_exp]
    simp [u]
  exact edge_cost hq hao hbo hr ha₀ hb₀ hs hg hT h hz
    (neg_ne_zero.mpr (Real.exp_pos _).ne') hn (hi.le.trans hu) (hd' _ (hi.trans_le ht))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet
