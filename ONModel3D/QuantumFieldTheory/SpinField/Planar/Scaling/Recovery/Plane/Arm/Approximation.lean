module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Approximation.Rectangle
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Finite sums of bounded measurable products approximate complex functions in L². -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm

open MeasureTheory Set
open scoped ENNReal

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

/-- Bounded measurable products span a dense subspace of complex L² for every finite
measure on the product measurable space. -/
theorem approximateLp (q : Measure (A × B)) [IsFiniteMeasure q] (r : Lp ℂ 2 q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (u : Fin n → A → ℂ) (v : Fin n → B → ℂ),
      (∀ i, Measurable (u i) ∧ ∃ C : ℝ, ∀ a, ‖u i a‖ ≤ C) ∧
      (∀ i, Measurable (v i) ∧ ∃ C : ℝ, ∀ b, ‖v i b‖ ≤ C) ∧
      ∃ hs : MemLp (fun p : A × B => ∑ i, u i p.1 * v i p.2) 2 q,
        ‖r - hs.toLp _‖ < ε := by
  classical
  obtain ⟨f, hf, hd⟩ := Metric.mem_closure_iff.mp (dense_rectangleLp q r) ε hε
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  let n := Fintype.card c.support
  let e : Fin n ≃ c.support := (Fintype.equivFin c.support).symm
  let R (i : Fin n) : Rectangle A B := (e i).val
  let u (i : Fin n) : A → ℂ := (R i).1.val.indicator (fun _ => c (R i))
  let v (i : Fin n) : B → ℂ := (R i).2.val.indicator (fun _ => 1)
  refine ⟨n, u, v, ?_, ?_, ?_⟩
  · intro i
    refine ⟨measurable_const.indicator (R i).1.property, ‖c (R i)‖, ?_⟩
    intro a
    by_cases ha : a ∈ (R i).1.val <;> simp [u, ha]
  · intro i
    refine ⟨measurable_const.indicator (R i).2.property, 1, ?_⟩
    intro b
    by_cases hb : b ∈ (R i).2.val <;> simp [v, hb]
  · have hsum : ∑ i, c (R i) • rectangleLp q (R i) = f := by
      calc
        _ = ∑ j : c.support, c j.val • rectangleLp q j.val :=
          Fintype.sum_equiv e (fun i => c (R i) • rectangleLp q (R i))
            (fun j => c j.val • rectangleLp q j.val) (fun _ => rfl)
        _ = f := (Finset.sum_coe_sort c.support (fun j => c j • rectangleLp q j)).trans hc
    have hterm (i : Fin n) :
        ⇑(c (R i) • rectangleLp q (R i)) =ᵐ[q]
          fun p : A × B => u i p.1 * v i p.2 := by
      filter_upwards [Lp.coeFn_smul (c (R i)) (rectangleLp q (R i)),
        indicatorConstLp_coeFn (p := 2) (hs := (R i).1.property.prod (R i).2.property)
          (c := (1 : ℂ))] with p h₁ h₂
      change rectangleLp q (R i) p =
        ((R i).1.val ×ˢ (R i).2.val).indicator (fun _ => (1 : ℂ)) p at h₂
      change (c (R i) • rectangleLp q (R i)) p = c (R i) * rectangleLp q (R i) p at h₁
      rw [h₁, h₂]
      by_cases ha : p.1 ∈ (R i).1.val <;> by_cases hb : p.2 ∈ (R i).2.val <;>
        simp [u, v, ha, hb]
    have hae : ⇑f =ᵐ[q] fun p : A × B => ∑ i, u i p.1 * v i p.2 := by
      rw [← hsum]
      filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => c (R i) • rectangleLp q (R i)),
        ae_all_iff.mpr hterm] with p hp ht
      simpa only [Finset.sum_apply, ht] using hp
    have hmem := (memLp_congr_ae hae).mp (Lp.memLp f)
    refine ⟨hmem, ?_⟩
    have hEq : f = hmem.toLp _ := Lp.ext (hae.trans hmem.coeFn_toLp.symm)
    rwa [← hEq, ← dist_eq_norm]

/-- Function form of product approximation, measured in the extended L² seminorm. -/
theorem approximate (q : Measure (A × B)) [IsFiniteMeasure q] {r : A × B → ℂ}
    (hr : MemLp r 2 q) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (u : Fin n → A → ℂ) (v : Fin n → B → ℂ),
      (∀ i, Measurable (u i) ∧ ∃ C : ℝ, ∀ a, ‖u i a‖ ≤ C) ∧
      (∀ i, Measurable (v i) ∧ ∃ C : ℝ, ∀ b, ‖v i b‖ ≤ C) ∧
      eLpNorm (r - fun p : A × B => ∑ i, u i p.1 * v i p.2) 2 q < ENNReal.ofReal ε := by
  obtain ⟨n, u, v, hu, hv, hs, h⟩ := approximateLp q (hr.toLp r) hε
  refine ⟨n, u, v, hu, hv, ?_⟩
  let s : A × B → ℂ := fun p => ∑ i, u i p.1 * v i p.2
  have heq := (Lp.coeFn_sub (hr.toLp r) (hs.toLp s)).trans
    (hr.coeFn_toLp.sub hs.coeFn_toLp)
  rw [Lp.norm_def, eLpNorm_congr_ae heq] at h
  exact (ENNReal.ofReal_toReal (hr.sub hs).eLpNorm_ne_top) ▸
    (ENNReal.ofReal_lt_ofReal_iff hε).mpr h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm
end
