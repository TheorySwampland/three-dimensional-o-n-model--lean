module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Clip.Path
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Descending nodes reconstruct a Lipschitz ray using clipped differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Clip

open Critical Filter MeasureTheory Real Set
open Recovery.Plane (space)
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {M : VonNeumannAlgebra H} {j : space Q →ₗᵢ[ℂ] H}
    {σ L : ℝ} {n : ℕ} {Y : ℝ → Lp ℝ 2 Q.toMeasure}

theorem node_mem (hn : 0 < n) {i : ℕ} (hi : i ≤ n) :
    π - (i:ℝ)*(π/n) ∈ Icc 0 π :=
  ⟨sub_nonneg.mpr (normal hn hi),sub_le_self _ (by positivity)⟩

theorem nodes (hσ : 0 < σ)
    (hY : ∀ θ ∈ Icc 0 π, RayAction M j (Y θ) ∧ Tame Q.toMeasure rate σ (Y θ))
    (hD : ∀ θ ∈ Icc 0 π, ∀ φ ∈ Icc 0 π, θ ≠ φ →
      RayAction M j ((θ-φ)⁻¹ • (Y θ - Y φ)) ∧
      Tame Q.toMeasure rate σ ((θ-φ)⁻¹ • (Y θ - Y φ) : Lp ℝ 2 Q.toMeasure))
    (hL : σ^2/rate ≤ L) (hn : 0 < n) :
    ∃ (V : ℕ → Field 2 → ℝ) (Z : ℕ → Lp ℝ 2 Q.toMeasure),
      (∀ i ≤ n, Piece M j ((1+π)*L) ((1+π)*σ) ((1+π)*(4 * exp (-(rate/(2*σ^2))*L^2)))
        (Y (π-(i:ℝ)*(π/n))) (V i) (Z i)) ∧
      (∀ i < n, TraceAction M j ((π/n)*L) (fun ω => V (i+1) ω - V i ω)) := by
  have hr := rate_pos
  have hl : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hd : 0 < π/n := by positivity
  have hh := hY _ (node_mem hn (Nat.zero_le n))
  obtain ⟨v,z,ha,he,ht,hb⟩ := gauss hσ hL hh.1 hh.2
  refine path (X := fun i => Y (π-(i:ℝ)*(π/n))) (v := v) (z := z) hd hσ hl
    (by positivity) (normal hn le_rfl) ⟨ha,he,ht,hb⟩ ?_
  intro i hi
  let a := π-(i:ℝ)*(π/n)
  let b := π-((i+1:ℕ):ℝ)*(π/n)
  have hab : b-a = -(π/n) := by
    dsimp [a,b]
    rw [Nat.cast_succ]
    ring
  have h := hD b (node_mem hn hi) a (node_mem hn hi.le)
    (sub_ne_zero.mp (hab.trans_ne (neg_ne_zero.mpr hd.ne')))
  rw [hab,inv_neg,neg_smul] at h
  obtain ⟨w,u,hw,hu,ht',hb'⟩ := gauss hσ hL h.1 h.2
  refine ⟨fun ω => (-1:ℝ) * w ω,-u,⟨?_,?_,Polar.tame_neg ht',?_⟩⟩
  · have h₁ := hw.smul (-1)
    rw [abs_neg,abs_one,one_mul] at h₁
    exact h₁
  · filter_upwards [Lp.coeFn_neg u,hu] with ω h₁ h₂
    rw [h₁,Pi.neg_apply,h₂,neg_one_mul]
  · change ‖-u - (π/n)⁻¹ • (Y b - Y a)‖ ≤ _
    rw [← norm_neg,neg_sub,sub_neg_eq_add,add_comm]
    rwa [sub_neg_eq_add] at hb'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Clip
end
