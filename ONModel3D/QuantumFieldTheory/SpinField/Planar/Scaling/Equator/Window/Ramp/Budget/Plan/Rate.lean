module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Scale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Fix a common threshold for the two recursive child gaps and the
original trial. All exponent choices precede the public sample. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Reserve

open Filter

variable {α κ N u : ℝ} {J R : ℕ} {d : Rate} (a : Reserve α J)

theorem rate (C : ℝ) (p₀ : ℕ) (hk : 0 < κ) (hk' : κ ≤ 1) :
    ∃ d : Rate, C ≤ d.C ∧ p₀ ≤ d.p ∧ d.α = κ ∧ 1/(d.p:ℝ) ≤ a.γ := by
  obtain ⟨p,hp⟩ := exists_nat_ge (1/a.γ)
  let q := max 2 (max p p₀)
  have he : 2 ≤ q := le_max_left _ _
  have hq : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hm : 1/(q:ℝ) ≤ a.γ := by
    rw [div_le_iff₀ hq, mul_comm]
    exact (div_le_iff₀ a.width).mp (hp.trans (Nat.cast_le.mpr (by unfold q; omega)))
  obtain ⟨H,hH,hH'⟩ := ((eventually_ge_atTop ((8:ℝ)^q)).and
    ((tendsto_rpow_atTop hk).eventually_ge_atTop 4)).exists
  exact ⟨⟨q,κ,max C 1,H,he,hk,hk',le_max_right _ _,hH,hH'⟩,
    le_max_left _ _,(le_max_right _ _).trans (le_max_right _ _),rfl,hm⟩

theorem bound (h : Ready d R u N) (hu : 0 < u) (hp : 1/(d.p:ℝ) ≤ a.γ) :
    1/u ≤ N^a.γ := by
  have he : 0 < (d.p:ℝ) := by exact_mod_cast (show 0 < d.p by have := d.degree; omega)
  have hn : 1 ≤ N := by linarith only [h.two]
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hn hp)
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) h.width (by positivity : 0 ≤ 1/(d.p:ℝ)))
  rw [← Real.rpow_natCast_mul (by positivity),mul_div_cancel₀ _ he.ne',Real.rpow_one]

theorem room (hp : 1/(d.p:ℝ) ≤ a.γ) (ha : 26*a.β ≤ d.α) :
    4*a.β * ((3:ℕ) + 3 : ℝ) + 2 / d.p ≤ d.α := by
  have he : 2 / (d.p:ℝ) ≤ 2 * a.β := by
    rw [show (2:ℝ) / d.p = 2 * (1 / d.p) by rw [← mul_div_assoc,mul_one]]
    exact mul_le_mul_of_nonneg_left (hp.trans a.order) zero_le_two
  push_cast
  linarith only [he,ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Reserve
