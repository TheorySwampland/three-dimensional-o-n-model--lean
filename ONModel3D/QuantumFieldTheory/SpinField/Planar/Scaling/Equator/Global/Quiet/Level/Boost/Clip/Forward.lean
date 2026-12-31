module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Clip.Approximation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Ascending nodes reconstruct a Lipschitz ray using clipped differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Clip

open Critical Filter MeasureTheory Real Set
open Recovery.Plane (space)
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {M : VonNeumannAlgebra H} {j : space Q →ₗᵢ[ℂ] H}
    {σ L : ℝ} {n : ℕ} {Y : ℝ → Lp ℝ 2 Q.toMeasure}

theorem nodes_zero (hσ : 0 < σ)
    (hY : ∀ θ ∈ Icc 0 π, RayAction M j (Y θ) ∧ Tame Q.toMeasure rate σ (Y θ))
    (hD : ∀ θ ∈ Icc 0 π, ∀ φ ∈ Icc 0 π, θ ≠ φ →
      RayAction M j ((θ-φ)⁻¹ • (Y θ - Y φ)) ∧
      Tame Q.toMeasure rate σ ((θ-φ)⁻¹ • (Y θ - Y φ) : Lp ℝ 2 Q.toMeasure))
    (hL : σ^2/rate ≤ L) (hn : 0 < n) :
    ∃ (V : ℕ → Field 2 → ℝ) (Z : ℕ → Lp ℝ 2 Q.toMeasure),
      (∀ i ≤ n, Piece M j ((1+π)*L) ((1+π)*σ) ((1+π)*(4 * exp (-(rate/(2*σ^2))*L^2)))
        (Y ((i:ℝ)*(π/n))) (V i) (Z i)) ∧
      (∀ i < n, TraceAction M j ((π/n)*L) (fun ω => V (i+1) ω - V i ω)) := by
  have hr := rate_pos
  have hl : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hd : 0 < π/n := by positivity
  have hmem (i : ℕ) (hi : i ≤ n) : (i:ℝ)*(π/n) ∈ Icc 0 π :=
    ⟨by positivity,normal hn hi⟩
  have hh := hY _ (hmem 0 (Nat.zero_le n))
  obtain ⟨v,z,ha,he,ht,hb⟩ := gauss hσ hL hh.1 hh.2
  refine path (X := fun i => Y ((i:ℝ)*(π/n))) (v := v) (z := z) hd hσ hl
    (by positivity) (normal hn le_rfl) ⟨ha,he,ht,hb⟩ ?_
  intro i hi
  let a := (i:ℝ)*(π/n)
  let b := ((i+1:ℕ):ℝ)*(π/n)
  have hab : b-a = π/n := by
    dsimp [a,b]
    rw [Nat.cast_succ]
    ring
  have h := hD b (hmem _ hi) a (hmem _ hi.le) (sub_ne_zero.mp (hab.trans_ne hd.ne'))
  rw [hab] at h
  obtain ⟨w,u,hw,hu,ht',hb'⟩ := gauss hσ hL h.1 h.2
  exact ⟨w,u,hw,hu,ht',hb'⟩

variable (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    {x : Lp ℝ 2 Q.toMeasure}

theorem approximation_zero (hσ : 0 < σ)
    (hY : ∀ θ ∈ Icc 0 π, RayAction M j (Y θ) ∧ Tame Q.toMeasure rate σ (Y θ))
    (hD : ∀ θ ∈ Icc 0 π, ∀ φ ∈ Icc 0 π, θ ≠ φ →
      RayAction M j ((θ-φ)⁻¹ • (Y θ - Y φ)) ∧
      Tame Q.toMeasure rate σ ((θ-φ)⁻¹ • (Y θ - Y φ) : Lp ℝ 2 Q.toMeasure))
    (hcont : Continuous Y) (he : MemLp (fun w => exp (x w)) 2 Q.toMeasure)
    (hx : x = ∫ θ in 0..π, Lp.compMeasurePreserving _ (ht θ) (Y θ)) :
    ∃ c > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      ∃ V : ℕ → Field 2 → ℝ,
        (∀ i ≤ n, TraceAction M j ((1+π)*L) (V i)) ∧
        (∀ i < n, TraceAction M j ((π/n)*L) (fun w => V (i+1) w - V i w)) ∧
        ∃ hz : MemLp (fun w => exp ((π/n) * ∑ i ∈ Finset.range n,
          V i (tiltField ((i:ℝ)*(π/n)) w))) 2 Q.toMeasure,
          ‖j (expVector hz) - j (expVector he)‖ ≤ exp (-c*L^2) := by
  exact assemble ht id continuous_id (fun _ h => h) hσ
    (fun θ hθ => (hY θ hθ).2) (fun hL hn => nodes_zero hσ hY hD hL hn) hcont he hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Clip
end
