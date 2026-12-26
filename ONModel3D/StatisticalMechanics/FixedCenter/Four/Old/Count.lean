module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Old.Scene
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Old.Limit

/-! Transfer bounded tests of the terminal mean to one observation.
The terminal exponential moment then yields a uniform fourth moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Old

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ β B K : ℝ}

variable [Fintype V] [Fintype E] (G : Graph N V E) (t : E → ℝ) (i : Side E)

theorem one (h : Radial.Control G t m Δ i.1)
    (hm : (m:ℝ)*Δ ≤ Buffer.threshold G.β) (j : Fin m) :
    Radial.Control G t 1 (Polar.time Δ j) i.1 where
  ht := h.ht
  size := Convert.time_pos h.size j
  short := by
    simpa only [Nat.cast_one, one_mul] using Endpoint.time_small zero_le_one h.size h.short j
  bound := Buffer.integrable_bound G.pos (Convert.time_pos h.size j) (time_limit h.size hm j)
  inserts := h.inserts

variable [DecidableEq V] [DecidableEq E]

theorem truncated (h : Radial.Control G t m Δ i.1)
    (hm : (m:ℝ)*Δ ≤ Buffer.threshold G.β) (j : Fin m) (n : ℕ) :
    (∫ ω, min (Real.exp (Terminal.count G t i (Polar.time Δ j) (now ω (j.val+1)))) n
      ∂Tilted.law G t m Δ) ≤ upper G.β := by
  let s := Polar.time Δ j
  have hs : 0 < s := Convert.time_pos h.size j
  let F (z : Scene N V E) := min (Real.exp (reading G t i s z)) (n:ℝ)
  have hf : Measurable F := (continuous_reading G t i hs).rexp.measurable.min measurable_const
  have hb (z : Scene N V E) : |F z| ≤ n := by
    rw [abs_of_nonneg (show 0 ≤ F z by unfold F; positivity)]
    exact min_le_right _ _
  have he := Lifted.transfer_real G t h.ht h.size h.short j hf hb
    (fun p hp θ => by simp only [F, reading_shot G t i s hp])
  have ho := one G t i h hm j
  obtain ⟨hi, hu⟩ := Terminal.snapshot_bound G t i ho
  let g (x : Snapshot N V E) := Real.exp (G.gain t s x) * F (G.scatter s x)
  have hg : Measurable g := (Lifted.measurable_gain G t hs).exp.mul
    (hf.comp (Convert.continuous_scatter G s).measurable)
  have hn (x : Snapshot N V E) : 0 ≤ g x := by unfold g F; positivity
  have hl (x : Snapshot N V E) : g x ≤ Terminal.charge G t i s x :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_pos _).le
  rw [Tilted.integral_div G t h.size, div_le_iff₀ (Tilted.mass_pos G t), mul_comm (upper G.β)]
  refine he.trans_le ?_
  exact (Buffer.comparison hg hn hl hi hu).2.trans (mul_le_mul_of_nonneg_left
    (window G.pos hs (time_limit h.size hm j)) (Tilted.mass_pos G t).le)

theorem exponential (h : Radial.Control G t m Δ i.1)
    (hm : (m:ℝ)*Δ ≤ Buffer.threshold G.β) (j : Fin m) :
    Integrable (fun ω => Real.exp (Terminal.count G t i (Polar.time Δ j) (now ω (j.val+1))))
      (Tilted.law G t m Δ) ∧
    (∫ ω, Real.exp (Terminal.count G t i (Polar.time Δ j) (now ω (j.val+1)))
      ∂Tilted.law G t m Δ) ≤ upper G.β := by
  let := Tilted.probability G h.ht h.size h.short
  have hs := Convert.time_pos h.size j
  exact from_truncations
    (((Terminal.continuous_count G t i hs).comp (Convert.continuous_now m (j.val+1))).rexp.measurable)
    (fun _ => (Real.exp_pos _).le) (upper_pos G.β).le (truncated G t i h hm j)

theorem fourth_le {x : ℝ} (h : 0 ≤ x) : x^4 ≤ 256 * Real.exp x := by
  have hu : x ≤ 4 * Real.exp (x/4) := by linarith only [Real.add_one_le_exp (x/4)]
  refine (pow_le_pow_left₀ h hu 4).trans_eq ?_
  rw [mul_pow, ← Real.exp_natCast_mul]
  norm_num
  ring

theorem count (h : Radial.Control G t m Δ i.1)
    (hm : (m:ℝ)*Δ ≤ Buffer.threshold G.β) (j : Fin m) :
    Integrable (fun ω => Terminal.count G t i (Polar.time Δ j) (now ω (j.val+1)) ^ 4)
      (Tilted.law G t m Δ) ∧
    (∫ ω, Terminal.count G t i (Polar.time Δ j) (now ω (j.val+1)) ^ 4 ∂Tilted.law G t m Δ) ≤
      256 * upper G.β := by
  have hs := Convert.time_pos h.size j
  obtain ⟨hi, hu⟩ := exponential G t i h hm j
  refine Buffer.comparison
    (((Terminal.continuous_count G t i hs).comp (Convert.continuous_now m (j.val+1))).pow 4).measurable
    (fun _ => by positivity) (fun _ => fourth_le (Terminal.count_nonneg G t i hs _))
    (hi.const_mul 256) ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hu (by norm_num)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Old
end
