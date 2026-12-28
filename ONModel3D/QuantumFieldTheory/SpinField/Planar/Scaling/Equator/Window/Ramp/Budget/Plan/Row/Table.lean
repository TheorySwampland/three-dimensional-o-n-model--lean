module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Finite
import Mathlib.Tactic.Positivity

/-! Several independent readings may be attached to the same site.
Their summed precision controls the cost of that site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row

open Finset
open Trial.Magnetic (Tag)

structure Table (d : ℕ) (V : Finset Site) (D : Finset White.Tag)
    (X Z : ℝ) (b : ↥D → Tag) : Prop where
  pos : 0 < X
  limited : Bridge.Limited D Z
  support : ∀ e ∈ D, e.1 ∈ V
  volume : V.card ≤ d^3
  labels : ∀ e : ↥D, ∃ i, b e = tag X i e.val

namespace Table

variable {d : ℕ} {V : Finset Site} {D : Finset White.Tag}
    {X Z : ℝ} {b : ↥D → Tag} (h : Table d V D X Z b)

include h

theorem nonneg : 0 ≤ Z/X := by
  have hz : 0 ≤ Z :=
    (sum_nonneg (fun j hj => h.limited.1 j (mem_filter.mp hj).1)).trans (h.limited.2 0)
  exact div_nonneg hz h.pos.le

theorem coefficient (e : ↥D) : (b e).2.2 ^ 2 = e.val.2 / X := by
  obtain ⟨i,hi⟩ := h.labels e
  rw [hi]
  exact Real.sq_sqrt (div_nonneg (h.limited.1 _ e.property) h.pos.le)

theorem sum_le (f : Site → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ e : ↥D, (b e).2.2 ^ 2 * f e.val.1 ≤ Z/X * ∑ x ∈ V, f x := by
  simp only [h.coefficient]
  rw [sum_coe_sort D (fun e => e.2 / X * f e.1),
    ← sum_fiberwise_of_maps_to (g := Prod.fst) h.support,mul_sum]
  refine sum_le_sum fun x _ => ?_
  have he : (∑ e ∈ D.filter (fun e => e.1 = x), e.2 / X * f e.1) =
      (∑ e ∈ D.filter (fun e => e.1 = x), e.2 / X) * f x := by
    rw [sum_mul]
    exact sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]
  rw [he,← sum_div]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (h.limited.2 x) h.pos.le) (hf _)

theorem total : ∑ e : ↥D, (b e).2.2 ^ 2 ≤ Z/X * (d:ℝ)^3 := by
  have hs := h.sum_le (fun _ => 1) (fun _ => zero_le_one)
  simp only [mul_one,sum_const,nsmul_eq_mul] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h.volume) h.nonneg)

theorem means (m : Tag → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ e : ↥D, m (b e)^2 ≤ (b e).2.2^2 * M) :
    (∑ e : ↥D, m (b e)^2) ≤ Z/X * (d:ℝ)^3 * M := by
  refine (sum_le_sum fun e _ => hm e).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right h.total hM

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row
end
