module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.General
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose the band after fixing all physical rates and the polynomial cost exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Visit

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp}

open Peak (Sample)

variable {r : Rates} {k N : ℕ} {γ C K L R x y t : ℝ} {j : ℕ}


def rate (k : ℕ) := 2*(k:ℝ)+4

theorem rate_lower (k : ℕ) : 4 ≤ rate k := le_add_of_nonneg_left (by positivity)

theorem rate_pos (k : ℕ) : 0 < rate k := lt_of_lt_of_le (by norm_num) (rate_lower k)

structure Budget (r : Rates) (k : ℕ) (γ : ℝ) : Prop where
  positive : 0 < γ
  slow : 4*rate k*γ ≤ r.b_h
  sensor : 0 < r.b_h
  field : r.b_h ≤ r.b_f
  unit : r.b_f ≤ r.b
  exponent : r.b ≤ 1

theorem budget (hr : s.Room r 1 1) (k : ℕ) :
    ∀ᶠ γ in 𝓝[>] (0:ℝ), Budget r k γ := by
  have hp : 0 < 4*rate k := mul_pos (by norm_num) (rate_pos k)
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (div_pos hr.sensor.1 hp))] with γ hγ he
  have hh := hr.sensor.2
  have hf := hr.field.2
  have hi := hr.inner.2
  have ho := hr.outer.2
  rw [one_mul] at hh hf hi ho
  exact ⟨hγ,((lt_div_iff₀' hp).mp he).le,hr.sensor.1,hh,hf.trans (hi.trans ho),hr.exponent.2⟩

theorem Budget.speed (h : Budget r k γ) : 4*γ ≤ 1 := by
  have hu := h.slow.trans (h.field.trans (h.unit.trans h.exponent))
  linarith only [hu,mul_le_mul_of_nonneg_right (rate_lower k) h.positive.le,h.positive]

theorem Budget.payment (h : Budget r k γ) (hx : 0 ≤ x) (hm : x ≤ 2*(γ*y)) :
    2*(rate k*x) ≤ r.b_h*y := by
  have hy : 0 ≤ y := nonneg_of_mul_nonneg_right (by linarith only [hx,hm] : 0 ≤ γ*y) h.positive
  linarith only [mul_le_mul_of_nonneg_left hm (rate_pos k).le,
    mul_le_mul_of_nonneg_right h.slow hy]

theorem small (k : ℕ) (hx : 2 ≤ x) : exp (-(rate k*x)) ≤ 1/8 := by
  have hh := mul_le_mul (rate_lower k) hx (by norm_num) (rate_pos k).le
  rw [exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  linarith only [hh,add_one_le_exp (rate k*x)]

theorem paid (k : ℕ) (x : ℝ) :
    exp (2*x)^k * exp (-(rate k*x)) = exp (-(4*x)) := by
  rw [← exp_natCast_mul,← exp_add]
  congr 1
  unfold rate
  ring

theorem radius (k : ℕ) (hx : 0 ≤ x) : exp (2*x) ≤ exp (rate k*x) :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right ((by norm_num : (2:ℝ) ≤ 4).trans (rate_lower k)) hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Visit
end
