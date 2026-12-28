module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Unit
import Mathlib.Tactic.Linarith

/-! Pricing at four times the return radius controls a whole annulus.
On the inner return this admits every probe in the annulus. On the
outer return it compares the two normalizations uniformly. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg

open Filter Collision QFTInfra.Foundation
open FirstZero.Orbit (Cycle Priced)
open Critical.Interaction (radius)

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {q : Cycle}

private theorem annulus {L : Filter ℝ} (h : Control ν z Γ)
    (hp : Priced Γ L) (hl : ∀ᶠ r in L, 0 < r) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ r in L, ∀ {s t : ℝ}, r/2 ≤ s → 0 < t → t ≤ 4*r →
      Γ.rate s ≤ K * Γ.radial t := by
  obtain ⟨C,hC,hc⟩ := hp 4 (by norm_num)
  refine ⟨16*C, by linarith only [hC], ?_⟩
  filter_upwards [hl,hc] with r hr hu s t hs ht htr
  have h₁ := (h.anti (by positivity : 0 < r/4)
    (by linarith only [hr,hs] : r/4 ≤ s)).trans (h.quarter hr)
  have h₂ := hu.trans (mul_le_mul_of_nonneg_left (h.decrease ht htr) (by linarith only [hC]))
  rw [mul_assoc]
  exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))

theorem inner_check (h : SelectedAt ν S z μ Γ q) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ r in (q.radial : Filter ℝ), ∀ v : Point 2,
      r/2 ≤ ‖v‖ → ‖v‖ ≤ 2*r → Admissible Γ K v := by
  obtain ⟨K,hK,hb⟩ := annulus h.control h.inward q.radial_pos
  refine ⟨K,zero_lt_one.trans_le hK,?_⟩
  filter_upwards [q.radial_pos,hb] with r hr hu v hv hv'
  have hne : v ≠ 0 := norm_pos_iff.mp ((half_pos hr).trans_le hv)
  have ht : 0 < radius (0-v) := radius_pos (sub_ne_zero.mpr hne.symm)
  apply hu hv ht
  have hd := Ring.radius_le_two_norm (0-v)
  rw [zero_sub,norm_neg] at hd
  rw [zero_sub]
  linarith only [hd,hv']

theorem outer_check (h : SelectedAt ν S z μ Γ q) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ r in q.far, 0 < r ∧
      1/K ≤ Γ.radial r / Γ.rate (r/2) ∧ Γ.radial r / Γ.rate (r/2) ≤ 1 := by
  have hp : ∀ᶠ r in q.far, 0 < r := (eventually_gt_atTop 0).filter_mono q.far_le
  obtain ⟨K,hK,hb⟩ := annulus h.control h.outward hp
  refine ⟨K,hK,?_⟩
  filter_upwards [hp,hb] with r hr hu
  have ht := Γ.pos (half_pos hr)
  refine ⟨hr, (div_le_div_iff₀ (zero_lt_one.trans_le hK) ht).mpr ?_, (div_le_one ht).mpr ?_⟩
  · rw [one_mul,mul_comm]
    exact hu le_rfl hr (by linarith only [hr])
  exact (h.control.dom hr).trans (h.control.anti (half_pos hr) (half_le_self hr.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg
