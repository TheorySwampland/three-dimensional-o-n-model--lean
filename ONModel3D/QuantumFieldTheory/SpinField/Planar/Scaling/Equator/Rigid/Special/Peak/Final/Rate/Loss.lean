module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Rate.Polynomial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Comparison of the three exponential errors after
inserting the logarithms of the field, sensor and source rates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Motion Source.Lattice
open QFTInfra.Foundation (Point)
open Optics (Moderate)
open scoped Topology

namespace Rate

open Final.Boundary

variable {B J₀ K m n R h G C A ε L J κ M : ℝ}

variable {V T d q f x : ℝ}

structure Growth (B J₀ K L : ℝ) : Prop where
  bulk : ∀ m ≥ (1:ℝ), Rate.bulk (exp m) ≤ exp (L*m)
  edge : ∀ m ≥ (1:ℝ), Rate.edge B J₀ K (exp m) ≤ exp (L*m)
  slope : ∀ m ≥ (1:ℝ), Optics.variation B (exp m) ≤ exp (L*m)

theorem growth (hb : 1 ≤ B) (hj : 1 ≤ J₀) (hk : 1 ≤ K) :
    ∃ L ≥ (1:ℝ), Growth B J₀ K L := by
  obtain ⟨L,hL,h₁,h₂,h₃⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((Band.eventual_price bulk_growth).and ((Band.eventual_price
      (edge_growth hb hj hk)).and (Band.eventual_price (optical_growth hb))))).exists
  exact ⟨L,hL,h₁,h₂,h₃⟩

theorem exponential (hb : 1 ≤ B) (hj : 1 ≤ J₀) (hk : 1 ≤ K) (hc : 1 ≤ C)
    (hv : 1 ≤ V) (hg : G ∈ Icc (0:ℝ) (exp (T*m))) (hl : Growth B J₀ K L)
    (hn : n ≤ m) (hm : 1 ≤ m) (h₁ : L*m - d ≤ -(2*x))
    (h₂ : L*m + T*m + 4*q - f/4 ≤ -(2*x)) (h₃ : 7*(J*m) - q/2 ≤ -(2*x)) :
    Final.Boundary.full B (exp m) (exp f) G J₀ (cost K (exp m) (exp (-q))) (V/exp d) n C
      (exp (J*m)) (exp (-q)) ≤ (V + 1 + 2*Approx.loss C)*exp (-(2*x)) := by
  have hv' := zero_le_one.trans hv
  have hc' := zero_le_one.trans hc
  have hp : 0 ≤ Approx.loss C := by unfold Approx.loss; positivity
  refine (separate hb hj hk hg.1 (exp_pos _).le (by positivity) hn).trans ?_
  rw [add_mul,add_mul V]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine (mul_le_mul_of_nonneg_right (hl.bulk _ hm) (by positivity : 0 ≤ V/exp d)).trans ?_
    rw [show exp (L*m)*(V/exp d) = V * exp (L*m-d) by rw [exp_sub]; ring]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr h₁) hv'
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul (hl.edge _ hm) hg.2 hg.1 (exp_pos _).le) (by positivity :
        0 ≤ (exp (-q))⁻¹^4)) (by positivity : 0 ≤ (exp f)^(-(1/4:ℝ)))).trans ?_
    rw [one_mul,← exp_neg,neg_neg,← exp_natCast_mul,← exp_mul,← exp_add,
      ← exp_add,← exp_add,exp_le_exp]
    norm_num
    linarith only [h₂]
  · rw [Real.sqrt_eq_rpow,← exp_mul,← exp_natCast_mul,
      show 2*(Approx.loss C*exp ((7:ℕ)*(J*m))*exp (-q*(1/2))) =
        2*Approx.loss C*(exp ((7:ℕ)*(J*m))*exp (-q*(1/2))) by ring,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by push_cast; linarith only [h₃]))
      (by positivity)

end Rate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
