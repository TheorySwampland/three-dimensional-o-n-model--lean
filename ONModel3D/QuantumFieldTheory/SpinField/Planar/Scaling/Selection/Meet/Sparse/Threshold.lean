module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.Thread
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Control the second moment of each selected high-order evaluation on
the original complete path. The final cutoff is fixed before passage to
the filter and can be arbitrarily large. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse

open Real Filter Finset

open scoped Topology

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ} {n : ι → ℕ} {B : ℕ}

/-- Any fixed polynomial loss on the number of steps can be paid by
one inverse square root of the scale. -/
theorem polynomial_cost (ha : PositiveScale l a)
    (hn : ∀ᶠ s in l, (n s : ℝ) ≤ window a s ^ B)
    {C : ℝ} (hC : 0 ≤ C) (d : ℕ) :
    ∀ᶠ s in l, C * ((n s : ℝ) + 1) ^ d ≤ (√(a s))⁻¹ := by
  have hw : ∀ᶠ s in l, C * ((n s : ℝ) + 1) ^ d ≤ window a s ^ (B*d+1) := by
    filter_upwards [ha.large, hn, ha.window_top.eventually_ge_atTop (C * 2^d)]
      with s h₁ h₂ h₃
    have hh : (n s:ℝ) + 1 ≤ 2 * window a s ^ B := by
      linarith only [h₂, one_le_pow₀ (n := B) h₁]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh d) hC).trans ?_
    rw [mul_pow, ← mul_assoc, pow_succ, pow_mul, mul_comm _ (window a s)]
    exact mul_le_mul_of_nonneg_right h₃ (pow_nonneg (pow_nonneg (zero_le_one.trans h₁) _) _)
  filter_upwards [ha.spatial _ _ hw _ (by norm_num : (0:ℝ) < 1/4), ha.pos,
    ha.window_top.eventually_ge_atTop 2] with s hs hp hl
  apply hs.trans
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp, ← Real.exp_neg, Real.exp_le_exp]
  unfold window at *
  linarith only [hl]

open WordJet WordJet.Thread PowerSeries

variable {F : ι → History} {z : ∀ s, Thread.Path (F s)} {k : ℕ}

/-- Moment checks involve local rows and the separation defect. No
moment of a full history appears in this input. -/
structure LocalSize (l : Filter ι) (a : ι → ℝ) (F : ι → History)
    (z : ∀ s, Thread.Path (F s)) (k B : ℕ) : Prop where
  length : ∀ᶠ s in l, ((F s).length : ℝ) ≤ window a s ^ B
  normalized : ∀ᶠ s in l, ∀ x ∈ (F s).law.atoms, ((z s).source x).Normalized (F s).length
  moments : ∀ m p : ℕ, ∀ᶠ s in l, ∀ y ∈ (range (F s).length).insertNone,
    ∑ x ∈ (F s).law.atoms, (F s).law.q x *
      (((z s).source x).localSize (testNorm k (a s)) m y) ^ p ≤ (a s)⁻¹

theorem LocalSize.coefficient (h : LocalSize l a F z k B) (ha : PositiveScale l a)
    {m j : ℕ} (hj : j ≤ m) :
    ∀ᶠ s in l, ∑ x ∈ (F s).law.atoms, (F s).law.q x *
      (testNorm k (a s) (coeff j ((z s).first x (F s).length))) ^ 2 ≤
        (√(a s))⁻¹ * (a s)⁻¹ := by
  let p := (j+1)*2
  filter_upwards [h.normalized, h.moments m p, ha.pos,
    polynomial_cost ha h.length (by positivity : (0:ℝ) ≤ 2 ^ p) (p+1)]
    with s hn hm hp he
  have hstep := Thread.moment (N := testNorm k (a s)) (F s).law.right (z s).source hn
    le_rfl hj 2 hm
  refine hstep.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (inv_nonneg.mpr hp.le)

theorem LocalSize.evaluation (h : LocalSize l a F z k B) (ha : PositiveScale l a)
    (m : ℕ) :
    ∀ᶠ s in l, ∑ x ∈ (F s).law.atoms, (F s).law.q x *
      Sparse.evaluation (z s) m x ^ 2 ≤ ((a s)⁻¹)^2 := by
  have hh := (eventually_all_finset (range (m+1))).mpr
    (fun j hj => h.coefficient ha (mem_range_succ_iff.mp hj))
  filter_upwards [hh, ha.pos, polynomial_cost ha h.length
    (by positivity : (0:ℝ) ≤ (m+1:ℝ)^3) 0] with s hs hp hc
  rw [pow_zero, mul_one] at hc
  refine (evaluation_second (z := z s) (k := k) (a := a s) (m := m)
    (fun j hj => hs j (mem_range_succ_iff.mpr hj))).trans ?_
  apply le_trans (mul_le_mul_of_nonneg_right hc (by positivity :
    0 ≤ (√(a s))⁻¹ * (a s)⁻¹))
  rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hp.le, sq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse
