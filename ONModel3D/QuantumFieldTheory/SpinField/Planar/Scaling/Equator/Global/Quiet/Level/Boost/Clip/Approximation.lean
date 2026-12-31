module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Clip.Quadrature
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Uniform exponential vector approximation by bounded endpoint actions
with successive differences controlled by the angular mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Clip

open Critical Filter MeasureTheory Real Set
open Recovery.Plane (space)
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {M : VonNeumannAlgebra H} {j : space Q →ₗᵢ[ℂ] H}
    {σ L : ℝ} {n : ℕ} {Y : ℝ → Lp ℝ 2 Q.toMeasure}

variable (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    {x : Lp ℝ 2 Q.toMeasure}

theorem absorb {a A : ℝ} (ha : 0 < a) (hA : 0 < A) :
    ∀ᶠ l : ℝ in atTop, A * exp (-a*l^2) ≤ exp (-(a/4)*l^2)^2 := by
  have ht : Tendsto (fun l : ℝ => a/2 * l^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop (by positivity)
  filter_upwards [ht.eventually (eventually_ge_atTop (log A))] with l hl
  rw [← exp_log hA,← exp_add,sq (exp _),← exp_add,exp_le_exp]
  linarith only [show log A ≤ a/2*l^2 from hl]

theorem assemble (f : ℝ → ℝ) (hf : Continuous f) (hfI : MapsTo f (Icc 0 π) (Icc 0 π))
    (hσ : 0 < σ)
    (hY : ∀ θ ∈ Icc 0 π, Tame Q.toMeasure rate σ (Y θ))
    (hnode : ∀ {L : ℝ} {n : ℕ}, σ^2/rate ≤ L → 0 < n →
      ∃ (V : ℕ → Field 2 → ℝ) (Z : ℕ → Lp ℝ 2 Q.toMeasure),
        (∀ i ≤ n, Piece M j ((1+π)*L) ((1+π)*σ) ((1+π)*(4 * exp (-(rate/(2*σ^2))*L^2)))
          (Y (f ((i:ℝ)*(π/n)))) (V i) (Z i)) ∧
        (∀ i < n, TraceAction M j ((π/n)*L) (fun ω => V (i+1) ω - V i ω)))
    (hcont : Continuous Y) (he : MemLp (fun w => exp (x w)) 2 Q.toMeasure)
    (hx : x = ∫ θ in 0..π, Lp.compMeasurePreserving _ (ht (f θ)) (Y (f θ))) :
    ∃ c > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      ∃ V : ℕ → Field 2 → ℝ,
        (∀ i ≤ n, TraceAction M j ((1+π)*L) (V i)) ∧
        (∀ i < n, TraceAction M j ((π/n)*L) (fun w => V (i+1) w - V i w)) ∧
        ∃ hz : MemLp (fun w => exp ((π/n) * ∑ i ∈ Finset.range n,
          V i (tiltField (f ((i:ℝ)*(π/n))) w))) 2 Q.toMeasure,
          ‖j (expVector hz) - j (expVector he)‖ ≤ exp (-c*L^2) := by
  have hr := rate_pos
  let a := rate/(2*σ^2)
  let b := π*((1+π)*σ)
  let A := π*((1+π)*4)+1
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨htx,hq⟩ := quadrature ht f hf hfI hY hcont hx
  have htx' : Tame Q.toMeasure rate b x :=
    htx.mono hr (by positivity) (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left hσ.le (le_add_of_nonneg_right pi_pos.le)) pi_pos.le)
  refine ⟨a/4,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (σ^2/rate),
    absorb ha (show 0 < 4*A*exp (4*(b^2/(2*rate))) by positivity)] with L hL hcost
  filter_upwards [eventually_gt_atTop (0:ℕ),Metric.tendsto_nhds.mp hq
    _ (exp_pos (-a*L^2))] with n hn he₁
  obtain ⟨V,Z,hZ,hV⟩ := hnode hL hn
  have hU : Tame Q.toMeasure rate b (total ht f n Z) :=
    total_tame ht f hn fun i hi => (hZ i hi.le).tame
  have hae := total_ae (V := V) (Z := Z) (n := n) ht f fun i hi => (hZ i hi.le).ae
  refine ⟨V,fun i hi => (hZ i hi).action,hV,(hU.congr hae).exp_mem hr hb,?_⟩
  rw [← expVector_congr (hU.exp_mem hr hb) _ hae,← map_sub,j.norm_map]
  have hu : ‖total ht f n Z - x‖ ≤ A * exp (-a*L^2) := by
    rw [dist_eq_norm] at he₁
    refine (norm_sub_le_norm_sub_add_norm_sub _ (total ht f n
      (fun i => Y (f ((i:ℝ)*(π/n))))) _).trans ?_
    have hh := total_error ht f (Z := Z) (U := fun i => Y (f ((i:ℝ)*(π/n)))) hn
      (fun i hi => (hZ i hi.le).error)
    refine (add_le_add hh he₁.le).trans_eq ?_
    dsimp [A,a]
    ring
  refine le_of_sq_le_sq ((expVector_compare _ _ hb hU htx' (by positivity) hu).trans ?_)
    (exp_pos _).le
  convert hcost using 1
  ring

theorem approximation (hσ : 0 < σ)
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
          V i (tiltField (π-(i:ℝ)*(π/n)) w))) 2 Q.toMeasure,
          ‖j (expVector hz) - j (expVector he)‖ ≤ exp (-c*L^2) := by
  refine assemble ht (fun t => π-t) (continuous_const.sub continuous_id) ?_ hσ
    (fun θ hθ => (hY θ hθ).2) (fun hL hn => nodes hσ hY hD hL hn) hcont he ?_
  · exact fun _ h => ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  · let F := fun θ => Lp.compMeasurePreserving _ (ht θ) (Y θ)
    change x = ∫ θ in 0..π, F (π-θ)
    rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]
    exact hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Clip
end
