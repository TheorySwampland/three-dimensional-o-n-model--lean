module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Bound
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Analytic interpolation across two complementary transfer gaps -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate

open Matrix
open Chess (openPath)
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator


variable {n d r b c : ℕ} {q : ℝ}

/-- A common analytic radius with thermal reserve on both sides of
the moving insertion. -/
structure Gaps (n d r b c : ℕ) (q : ℝ) : Prop where
  positive : 0 < r
  small : q ≤ 1
  room : ∃ R : ℝ, 0 < R ∧ n ≤ q*R ∧ r + d*R ≤ b ∧ r + d*R ≤ c

theorem Gaps.steps (h : Gaps n d r b c q) {j : ℤ} (hj : j.natAbs ≤ n) :
    ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ (k:ℤ) = b + d*j ∧ (l:ℤ) = c - d*j ∧ k+l = b+c := by
  obtain ⟨R,hR,hn,hb,hc⟩ := h.room
  have hn' := hn.trans (mul_le_of_le_one_left hR.le h.small)
  have hd := mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg (α := ℝ) d)
  have hk : r+d*n ≤ b := by exact_mod_cast ((add_le_add_right hd r).trans hb)
  have hl : r+d*n ≤ c := by exact_mod_cast ((add_le_add_right hd r).trans hc)
  have hj₁ : -(n:ℤ) ≤ j := by omega
  have hj₂ : j ≤ (n:ℤ) := by omega
  have h₁ := mul_le_mul_of_nonneg_left hj₁ (Int.natCast_nonneg d)
  have h₂ := mul_le_mul_of_nonneg_left hj₂ (Int.natCast_nonneg d)
  rw [mul_neg,← Int.natCast_mul] at h₁
  rw [← Int.natCast_mul] at h₂
  have hr := h.positive
  exact ⟨(b+d*j:ℤ).toNat,(c-d*j:ℤ).toNat,by omega,by omega,by omega,by omega,by omega⟩

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem unscale (A X Y : Matrix I I ℂ) (p a : ℝ) (k l : ℕ) :
    (Real.exp (-a):ℂ) * (A^k * (X * (A^l * Y))).trace =
      (Real.exp (((k+l:ℕ):ℝ)*p-a):ℂ) *
        (scale A p ^ k * (X * (scale A p ^ l * Y))).trace := by
  simp only [scale,smul_pow,mul_smul_comm,smul_mul_assoc,trace_smul,smul_eq_mul,
    ← Complex.ofReal_pow,← Real.exp_natCast_mul]
  rw [← mul_assoc (G := ℂ),← mul_assoc (G := ℂ),← Complex.ofReal_mul,← Complex.ofReal_mul,
    ← Real.exp_add,← Real.exp_add,Nat.cast_add]
  congr 3
  ring

theorem Gaps.samples (h : Gaps n d r b c q)
    {A X Y : Matrix I I ℂ} {p x y a M : ℝ} (hA : A.PosSemidef)
    (hT : (A^r).trace.re ≤ Real.exp (r*p))
    (hx : ‖X‖ ≤ Real.exp x) (hy : ‖Y‖ ≤ Real.exp y)
    (hM : ((b+c:ℕ):ℝ)*p+x+y-a ≤ M)
    {f : ℤ → ℂ}
    (hf : ∀ j : ℤ, j.natAbs ≤ n → ∀ k l : ℕ, 0 < k → 0 < l →
      (k:ℤ) = b+d*j → (l:ℤ) = c-d*j → k+l = b+c →
      f j = (Real.exp (-a):ℂ) * (A^k * (X * (A^l * Y))).trace) :
    Samples n (Real.exp M) q f := by
  obtain ⟨R,hR,hn,hb,hc⟩ := h.room
  have h₀ : (d:ℝ)*R ≤ c := by linarith only [hc,Nat.cast_nonneg (α := ℝ) r]
  refine samples_of_matrix (scale A p) (scale_pos hA _) (scale_norm_le hA h.positive hT)
    X Y (Real.exp (((b+c:ℕ):ℝ)*p-a) : ℂ) b c d r hR hn hb h₀ (scale_trace_le hT) ?_ ?_
  · rw [Complex.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le)
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith only [hM]
  · intro j hj
    obtain ⟨k,l,hk,hl,he,hg,hs⟩ := h.steps hj
    refine ⟨k,l,hk,hl,he,hg,?_⟩
    rw [hf j hj k l hk hl he hg hs,unscale,hs]

theorem negate_samples {B : ℝ} {f : ℤ → ℂ} (h : Samples n B q f) :
    Samples n B q (fun j => f (-j)) := by
  obtain ⟨R,g,hR,hn,hg,hB,hf⟩ := h
  refine ⟨R,fun z => g (-z),hR,hn,?_,?_,?_⟩
  · exact hg.comp (differentiable_neg.diffContOnCl)
      (fun z hz => by simpa only [Metric.mem_ball,dist_zero_right,norm_neg] using hz)
  · intro z hz
    exact hB (-z) (by simpa only [Metric.mem_sphere,dist_zero_right,norm_neg] using hz)
  · intro j hj
    simpa only [Int.cast_neg] using hf (-j) (by simpa using hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate
end
