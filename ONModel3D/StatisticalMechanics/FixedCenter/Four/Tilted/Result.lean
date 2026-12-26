module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Tilted.Snapshot
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload.Definition

/-! The tilted mesh starts above the lattice gain at every observation. Its quadratic cost is uniform in mesh size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tilted

open Finset MeasureTheory PhaseDiagram Moderate LeeYang
open Four.Stream
open Large.Plane (localRatio)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

variable [Fintype V] [Fintype E] (G : Graph N V E) (t : E → ℝ)

variable {t}

theorem first (ht : ∀ e, |2*t e| ≤ 1) (hΔ : 0 < Δ)
    (hb : Endpoint.cost 1 * (m*Δ) ≤ 1/(16*G.β)) (j : Fin m) :
    Integrable (fun ω => G.gain t (Polar.time Δ j) (now ω (j.val+1))) (law G t m Δ) ∧
    gain G t ≤ (∫ ω, G.gain t (Polar.time Δ j) (now ω (j.val+1)) ∂law G t m Δ) := by
  let s := Polar.time Δ j
  let a := G.gain t s
  have hs : 0 < s := Convert.time_pos hΔ j
  have hs' := Endpoint.time_small zero_le_one hΔ hb j
  have ht' := Lifted.half_field t ht
  have h := moment G ht' hs hs'
  obtain ⟨hi,hn,he⟩ := Lifted.transfer_id G t ht hΔ hb j
  constructor
  · rw [integrable G t hΔ]
    simpa only [density,weight,div_mul_eq_mul_div] using hi.div_const (mass G t)
  rw [integral_div G t hΔ,le_div_iff₀ (mass_pos G t)]
  refine le_trans ?_ (show _ = ∫ ω, weight G t Δ ω *
    G.gain t s (now ω (j.val+1)) ∂G.law m Δ from he.symm).le
  have hx (x) : (gain G t + 1) * Real.exp (a x) - mass G t ≤ Real.exp (a x) * a x := by
    have hz := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (gain G t - a x))
      (Real.exp_pos (a x)).le
    rw [← Real.exp_add,sub_add_cancel,exp_gain] at hz
    linarith only [hz]
  have h0 := integral_mono
    ((h.integrable.const_mul (gain G t+1)).sub (integrable_const (mass G t))) hn hx
  simp only [Pi.sub_apply,integral_sub (h.integrable.const_mul _) (integrable_const _),
    integral_const_mul, integral_scene G ht' hs hs',integral_const,probReal_univ,
    one_smul] at h0
  linarith only [h0]

theorem tilt (ht : ∀ e, |2*t e| ≤ 1) (hΔ : 0 < Δ)
    (hb : Endpoint.cost 1 * (m*Δ) ≤ 1/(16*G.β)) :
    Reload.Tilt (G.law m Δ) (density G t Δ) (gain G (fun e => 2*t e)) where
  measurable := measurable_density G t m Δ
  nonneg ω := (density_pos G t hΔ ω).le
  integrable := integrable_density G (Lifted.half_field t ht) hΔ hb
  mass := integral_density G (Lifted.half_field t ht) hΔ hb
  sq_integrable := (square G ht hΔ hb).1
  sq_le := (square G ht hΔ hb).2

theorem tilt_le {u : ℝ} (hu : 2*u ≤ 1) (ht : ∀ e, |t e| ≤ u)
    (hΔ : 0 < Δ) (hb : Endpoint.cost 1 * (m*Δ) ≤ 1/(16*G.β)) :
    Reload.Tilt (G.law m Δ) (density G t Δ) (4*Fintype.card E*G.β*u^2) where
  measurable := measurable_density G t m Δ
  nonneg ω := (density_pos G t hΔ ω).le
  integrable := integrable_density G (fun e => (ht e).trans (by linarith)) hΔ hb
  mass := integral_density G (fun e => (ht e).trans (by linarith)) hΔ hb
  sq_integrable := (square_le G hu ht hΔ hb).1
  sq_le := (square_le G hu ht hΔ hb).2

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tilted
end
