module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Exchange
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fix the moment before selecting the temperature and the lattice
row. The per-candidate remainder then has any prescribed power. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open StatisticalMechanics.PhaseDiagram Filter
open Equator.Window.Ramp.Budget Equator.Window.Ramp.Budget.Plan.Scale

variable {α : ℝ} {J : ℕ}

theorem exchange (ht : Current.BoundedTwist) (ha : 0 < α) (hh : 0 < Plan.Scale.step J)
    (p : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ (b : Length.Band) (R : ℕ) (t : Grid (XY.freeState b) R N),
      t.α = α → t.J = J → (R:ℝ)*m b ≤ 1 → t.Bounded ∧ t.Exchange (N^(-p)) := by
  let h := Plan.Scale.step J
  have he : 0 < epsilon α * h := mul_pos (epsilon_pos ha) hh
  obtain ⟨u,hu⟩ := exists_nat_gt ((1+p)/(epsilon α * h))
  let k := 2 * (u+1)
  have hk : 1 + p ≤ epsilon α*h/2 * k := by
    rw [div_lt_iff₀ he] at hu
    unfold k
    push_cast
    linarith only [hu,he]
  obtain ⟨T,B,A,M,_,_,_,_,h₁⟩ := exchange_price ht k (even_two.mul_right _) (by omega)
  obtain ⟨C,_,h₂⟩ := bounded ht
  have hs := sigma_pos ha hh
  have hσ : 0 < sigma α h / 4 := div_pos hs (by norm_num)
  filter_upwards [eventually_ge_atTop M,(tendsto_rpow_atTop hs).eventually_ge_atTop T,
    (tendsto_rpow_atTop hσ).eventually_ge_atTop (max (max B C) (A^2))]
    with N hM hT hU b R t hα hJ hm
  have hN := t.size.base
  have hθ : t.θ = (N^(sigma α h / 4))⁻¹ := by
    rw [θ,omega,hα,hJ,neg_div,Real.rpow_neg hN.le]
  have bound (D : ℝ) (hD : D ≤ max (max B C) (A^2)) : t.θ*D ≤ 1 := by
    rw [hθ,inv_mul_le_iff₀ (by positivity),mul_one]
    exact hD.trans hU
  have hw := h₂ t hm (bound C ((le_max_right B _).trans (le_max_left ..)))
  have hp : (T:ℝ) ≤ N^t.σ := by rw [σ,hα,hJ]; exact hT
  have ha' := bound (A^2) (le_max_right ..)
  rw [mul_comm] at ha'
  have h₃ := h₁ t hm hp (bound B ((le_max_left B C).trans (le_max_left ..))) ha' hw
  have hle : M * (N^(-(epsilon t.α*Plan.Scale.step t.J)/2))^k ≤ N^(-p) := by
    rw [hα,hJ,← Real.rpow_mul_natCast hN.le]
    refine (mul_le_mul_of_nonneg_right hM (by positivity)).trans ?_
    simpa only [Real.rpow_one] using (show N^((1:ℝ)) *
      N^(-(epsilon α*h)/2*(k:ℝ)) ≤ N^(-p) by
        rw [← Real.rpow_add hN]
        exact Real.rpow_le_rpow_of_exponent_le t.size.one (by linarith only [hk]))
  refine ⟨hw,?_⟩
  intro i hi o ho L S hL hS hP f hf hof
  exact (h₃ i hi o ho L S hL hS hP f hf hof).trans (add_le_add le_rfl hle)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
