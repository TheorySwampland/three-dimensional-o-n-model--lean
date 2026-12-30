module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Edge.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Cut.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform pricing at the scale of the slit. One larger spherical
cap suffices for all the smaller transverse tests around the same
point. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Edge

open Set Real Metric
open Strong.Opening (frameCharge)
open UniqueCFT.Entropy.PulseWord.Algebra (join)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x : H}
    {N V R : Set ℂ} {c : ℂ} {u : Circle} {s d C K b β : ℝ} {k : ℕ}

local notation "𝓜" => planeNet G.net

open Filter Loop.Time
open Corner (Rotations)
open UniqueCFT.Entropy.PulseWord.Algebra (anti le_join_right)
open UniqueCFT.Geometry.Wedge (Motion conjugate)

variable {ξ : ℝ → H} {F : ℝ → ℝ} {Δ L A B m T : ℝ}

theorem chart_charge (hm : Seamless 𝓜) (h : Read.Cut.Chart N c d β k)
    (hd : ball c (2*d) ⊆ R) (hv : V ⊆ closedBall c (d/4))
    (hc : Controls (𝓜 R) G.vacuum x A)
    (hb : Read.SlitBound (𝓜 R) G.vacuum (𝓜 (N ∩ ball c d))
      (join (𝓜 (N ∩ ball c d)) (𝓜 (ball c d)).commutant) (𝓜 V) B) :
    frameCharge x 𝓜 N (ball c d) V ≤ ENNReal.ofReal (A*B) := by
  have hp : 𝓜 (ball c d) ≤ 𝓜 R := hm.planar.isotone
    ((ball_subset_ball (by linarith only [h.size] : d ≤ 2*d)).trans hd)
  have hq : 𝓜 V ≤ 𝓜 (ball c d) := hm.planar.isotone
    (hv.trans (closedBall_subset_ball (by linarith only [h.size])))
  exact hc hb ((hm.planar.isotone inter_subset_right).trans hp)
    (.inr ((anti hp).trans (le_join_right _ _))) (hq.trans hp)

variable [TopologicalSpace.SeparableSpace H] {τ : ℕ → ℝ} {W : Filter Light.Index}

theorem price (q : Lower.Source G τ W) (hr : Rotations G ξ)
    (hg : Regional G) (h : Caps G ξ F Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hv : ∀ T, ‖ξ T‖ = 1) :
    Priced G ξ F Δ := by
  intro K β hK hβ k
  obtain ⟨B,hB,hg⟩ := hg β hβ k
  obtain ⟨L,hL,hl⟩ := h.controls hΔ hv
  let A := 2*K+1
  have hA : 1 ≤ A := by unfold A; linarith only [hK]
  have ha := zero_lt_one.trans_le hA
  refine ⟨L*(4*A)^36*B,by positivity,fun σ hσ => ?_⟩
  have hm := tendsto_rpow_atTop (show 0 < 1/(3-Δ) from one_div_pos.mpr (by linarith only [hΔ.2]))
  have ht := (((tendsto_rpow_neg_atTop hσ.1).comp hm).const_mul A).const_mul 2
  rw [mul_zero,mul_zero] at ht
  filter_upwards [hl σ hσ.2,eventually_gt_atTop 0,ht.eventually_lt_const
    (by norm_num : (0:ℝ) < 1/100)] with T hT hpos hsmall
  intro m b N c d V hc hd hg' ho hi hu
  obtain ⟨g⟩ := hg'
  have hm' : 0 < m := Real.rpow_pos_of_pos hpos _
  have hb : 0 < b := Real.rpow_pos_of_pos hm' _
  obtain ⟨R,hR,hD,hS,r,hr',u,hΩ,hx,hE⟩ := cap q hr hc (mul_pos ha hb) hsmall.le
  have hs : ball c (2*d) ⊆ R := by
    refine (ball_subset_ball ?_).trans hS
    unfold A
    linarith only [hb,hd]
  have hr₀ : b ≤ r := (le_mul_of_one_le_left hb.le hA).trans hr'.1
  have hr₁ : r ≤ 1 := by
    have hsmall' : 2*(A*b) < 1/100 := hsmall
    linarith only [hr'.2,hsmall']
  have he : Controls (𝓜 R) G.vacuum (ξ T) (L*(m*r)^36) :=
    hT r hr₀ hr₁ (𝓜 R) u hΩ (hx T) hE
  have hf := hg N c d g V R ho hi hu hR hD hs
  refine (chart_charge ⟨q.planar,q.circles⟩ g hs hi he hf).trans (ENNReal.ofReal_le_ofReal ?_)
  have hl' := mul_le_mul_of_nonneg_left hr'.2 hm'.le
  have hh := pow_le_pow_left₀ (mul_nonneg hm'.le (hb.le.trans hr₀)) hl' 36
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hL.le)
    (zero_le_one.trans hB)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Edge
