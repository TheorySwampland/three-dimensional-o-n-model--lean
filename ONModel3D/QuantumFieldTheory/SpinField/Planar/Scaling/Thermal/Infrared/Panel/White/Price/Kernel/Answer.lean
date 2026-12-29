module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price.Kernel.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The squared charge used by the Walsh deletion estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price

open Finset StatisticalMechanics NonGaussian.Threshold
open Equator.Window.Ramp.Budget.Plan.Scale
open scoped BigOperators
variable {ν : State} {α C : ℝ} {R : ℕ}

theorem squared_price {ι : Type*} (a : Power.Row ν α C R) (S : Finset ι)
    (p : ι → Site) (i : ι) {r t : ℕ} {N u x δ σ X H θ K : ℝ}
    (hr : 1 ≤ r) (hN : 1 < N) (hcap : radius r N 1 ≤ R)
    (hu : 0 ≤ u) (hδ : 0 ≤ δ) (huδ : u + δ ≤ 1) (hx : x ≤ 1)
    (ht : 1 ≤ t) (htx : t ≤ radius r N x) (hσ : 0 ≤ σ) (hX : 0 ≤ X) (hH : 0 ≤ H)
    (hgeo : (radius r N x : ℝ)/t ≤ H*N^σ ∨ ∃ j ∈ S,
      (radius r N x : ℝ)/t ≤ H*N^σ * (X / (1 + (Equator.Window.Prediction.gap (p i) (p j) : ℝ)))) :
    let ρ := 3/2-2*α
    (θ * (K * leg ν t / leg ν (radius r N (u+δ)))) ^ 2 ≤
      (θ*K)^2 * C^4 * (2:ℝ)^ρ * H^ρ * N^(Q ν r N u - Q ν r N x + 2*δ + 2*σ) *
        (1 + ∑ j ∈ S, kernel X ρ (p i) (p j)) := by
  let ρ := 3/2-2*α
  let l := radius r N (u+δ)
  let e := Q ν r N u - Q ν r N x + 2*δ
  have hn := zero_lt_one.trans hN
  have hρ : 0 ≤ ρ := by dsimp [ρ]; linarith only [a.small]
  have hρ' : ρ ≤ 2 := by dsimp [ρ]; linarith only [a.pos]
  have hrow := axial_price a hr hN hcap hu hδ huδ hx ht htx
  have hnear := nearest_price S p i (by positivity) hX hH hN.le hσ hρ hρ' hgeo
  have hfac : 0 ≤ C^4 * (2:ℝ)^ρ * N^e := by positivity
  change (θ * (K * leg ν t / leg ν l)) ^ 2 ≤
    (θ*K)^2 * C^4 * (2:ℝ)^ρ * H^ρ * N^(e+2*σ) *
      (1 + ∑ j ∈ S, kernel X ρ (p i) (p j))
  rw [show θ * (K * leg ν t / leg ν l) = (θ*K) * (leg ν t / leg ν l) by ring,
    mul_pow, div_pow, Probe.leg_sq a.free, Probe.leg_sq a.free]
  refine (mul_le_mul_of_nonneg_left
    (hrow.trans (mul_le_mul_of_nonneg_left hnear hfac)) (sq_nonneg (θ*K))).trans_eq ?_
  rw [Real.rpow_add hn e (2*σ)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price
end
