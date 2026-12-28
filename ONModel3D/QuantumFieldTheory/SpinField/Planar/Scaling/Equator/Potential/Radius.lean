module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two-radius formula before its integration constant is identified. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

variable {V W : ℕ → ℝ → ℝ → ℝ} {G : ℕ → ℝ → ℝ} {t : ℕ → ℝ}
  {f : ℝ → ℝ} {a : ℕ} {x y c : ℝ}

namespace Variation

private theorem leg (h : Variation V G W) (e : Expense W t)
    (hf : ∀ u v, IntervalIntegrable f volume u v) (k i : ℕ)
    (hx : |x| ≤ a) (hy : |y| ≤ a) :
    |V k (t i + x) (t i + y) - V k (t i) (t i + y) -
      Real.pi / 2 * (∫ s in (0 : ℝ)..x, f s)| ≤
      Real.pi / 2 * mass a (fun s => G k (t i + s) - f s) + Real.pi * e.cost a k i := by
  have hr := h.radial_error hf hx k (t i)
  have hw := segment_le (f := fun s => W k (t i + s) (t i + y)) hx (e.integrable a k i)
    (fun s hs => e.dominates a k i s hs y hy)
  rw [h.change, show ∀ m b r q : ℝ, m + Real.pi / 2 * b + Real.pi * r - m -
      Real.pi / 2 * q = Real.pi / 2 * (b - q) + Real.pi * r from fun _ _ _ _ => by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (half_pos Real.pi_pos), abs_of_pos Real.pi_pos]
  exact add_le_add (mul_le_mul_of_nonneg_left hr (half_pos Real.pi_pos).le)
    (mul_le_mul_of_nonneg_left hw Real.pi_pos.le)

/-- Use the same angular cost for both coordinate legs. -/
theorem error (h : Variation V G W) (e : Expense W t)
    (hf : ∀ u v, IntervalIntegrable f volume u v) (k i : ℕ)
    (hx : |x| ≤ a) (hy : |y| ≤ a) (c : ℝ) :
    |V k (t i + x) (t i + y) -
      ((c + Real.pi * ∫ s in (0 : ℝ)..x, f s) + (c + Real.pi * ∫ s in (0 : ℝ)..y, f s)) / 2| ≤
      |V k (t i) (t i) - c| + Real.pi * mass a (fun s => G k (t i + s) - f s) +
        (2 * Real.pi) * e.cost a k i := by
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp (h.leg e hf k i hx hy)
  have hh := h.leg e hf k i hy (show |(0 : ℝ)| ≤ a by simp)
  rw [add_zero, h.symm k (t i + y)] at hh
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp hh
  exact abs_le.mpr ⟨by linarith only [hx₁, hy₁, neg_abs_le (V k (t i) (t i) - c)],
    by linarith only [hx₂, hy₂, le_abs_self (V k (t i) (t i) - c)]⟩

private theorem read_selected (h : Variation V G W) (e : Expense W t)
    (hf : ∀ u v, IntervalIntegrable f volume u v) (hr : Radial G t f)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (hd : Tendsto (fun z : ℕ × ℕ => V z.1 (t (σ z.2)) (t (σ z.2))) angles (𝓝 c))
    (hw : ∀ a, Tendsto (fun z : ℕ × ℕ => e.cost a z.1 (σ z.2)) angles (𝓝 0)) :
    Reads V (t ∘ σ) (fun x => c + Real.pi * ∫ s in (0 : ℝ)..x, f s) := by
  intro R ε he
  obtain ⟨a, ha⟩ := exists_nat_ge R
  have hl := (((hd.sub_const c).abs.add (((hr a).comp (reindex hσ)).const_mul Real.pi)).add
    ((hw a).const_mul (2 * Real.pi)))
  rw [sub_self, abs_zero, mul_zero, mul_zero, add_zero, add_zero] at hl
  filter_upwards [eventually_curry_iff.mp (hl.eventually_lt_const he)] with k hk
  filter_upwards [hk] with i hi x y hx hy
  exact (h.error e hf k (σ i) (hx.trans ha) (hy.trans ha) c).trans_lt hi

/-- Extract the diagonal constant and discard the work simultaneously.
The vanishing work remains available for the loop estimate on exactly
the same selected column. -/
theorem extract (h : Variation V G W) (e : Expense W t)
    (hf : ∀ u v, IntervalIntegrable f volume u v) (hr : Radial G t f)
    (ho : ∀ i j : ℕ, i ≤ j → ∀ x y, V j x y ≤ V i x y)
    {C : ℝ} (hb : ∀ᶠ k in atTop, ∀ᶠ i in atTop, |V k (t i) (t i)| ≤ C) :
    ∃ (σ : ℕ → ℕ) (c : ℝ), StrictMono σ ∧
      Reads V (t ∘ σ) (fun x => c + Real.pi * ∫ s in (0 : ℝ)..x, f s) ∧
      ∀ a, Tendsto (fun z : ℕ × ℕ => e.cost a z.1 (σ z.2)) angles (𝓝 0) := by
  obtain ⟨σ, hσ, hw⟩ := e.work.subsequence
  obtain ⟨τ, c, hτ, hd⟩ := diagonal_subsequence (v := fun j i => V j (t (σ i)) (t (σ i)))
    (fun _ _ hij _ => ho _ _ hij _ _)
    (hb.mono fun _ hk => hσ.tendsto_atTop.eventually hk)
  have hw' := fun a => (hw a).comp (reindex hτ.tendsto_atTop)
  have hst := hσ.comp hτ
  exact ⟨σ ∘ τ, c, hst, h.read_selected e hf hr hst.tendsto_atTop hd hw', hw'⟩

end Variation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
