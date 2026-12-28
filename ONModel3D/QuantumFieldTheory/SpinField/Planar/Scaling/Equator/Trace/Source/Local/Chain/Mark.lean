module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Noise

/-! Fourth moment of the centered product of any number of noisy
magnetic outputs. There is no independence estimate on the signals
and no price for the full dimension of the ordinary table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report

open Critical NonGaussian MeasureTheory ProbabilityTheory
open Stress.Fixed Stress.Fixed.Construction
open Mesh Posterior
open Mesh.Chain (MeanAbs)
open Mesh.Chain.Detector (joint)
open Response.Probe (Sample Bounds)

variable {I : Type} [Fintype I] {ν : Grid.Law} {T : Grid.Table I}
    {h a B : ℝ} {n : ℕ}

def mark (T : Grid.Table I) (e : Fin n ↪ I × Fin 2) (c : ℝ) (p : Sample I) : ℝ :=
  (∏ k, output T.signal p (e k)) - c

def markCost (a B c : ℝ) (n : ℕ) :=
  8 * (1 + n * outputCost a B (n * 4) + |c| ^ 4)

private theorem product_bound (f : Fin n → ℝ) :
    |∏ j, f j| ^ 4 ≤ 1 + ∑ j, |f j| ^ (n * 4) := by
  cases isEmpty_or_nonempty (Fin n)
  · simp
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |f j|) Finset.univ_nonempty
  have hp : |∏ j, f j| ≤ |f i| ^ n := by
    rw [Finset.abs_prod, ← Fin.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hi
  refine (pow_le_pow_left₀ (abs_nonneg _) hp 4).trans ?_
  rw [← pow_mul]
  exact (Finset.single_le_sum (f := fun j => |f j| ^ (n * 4))
    (fun _ _ => by positivity) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

omit [Fintype I] in
private theorem mark_bound (T : Grid.Table I) (e : Fin n ↪ I × Fin 2) (c : ℝ) (p : Sample I) :
    (mark T e c p ^ 2) ^ 2 ≤
      8 * (1 + (∑ k, |output T.signal p (e k)| ^ (n * 4)) + |c| ^ 4) := by
  let f (k : Fin n) := output T.signal p (e k)
  rw [← pow_mul, ← Even.pow_abs (by decide : Even (2 * 2)), mark]
  have h := (add_pow_le (abs_nonneg (∏ k, f k)) (abs_nonneg c) 4)
  norm_num at h
  exact (pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) 4).trans
    (h.trans (mul_le_mul_of_nonneg_left (add_le_add (product_bound f) le_rfl)
      (by norm_num)))

omit [Fintype I] in
theorem measurable_mark (ht : Bounds ν h a B T) (e : Fin n ↪ I × Fin 2) (c : ℝ) :
    Measurable (mark T e c) := by
  have hm := measurable_output fun j => (ht.signal j).measurable
  exact (Finset.measurable_fun_prod _ (fun k _ =>
    (measurable_pi_apply (e k)).comp hm)).sub measurable_const

theorem mark_square (ht : Bounds ν h a B T) (ha : 0 < a) (hB : 1 ≤ B)
    (e : Fin n ↪ I × Fin 2) (c : ℝ) :
    Cluster.Square (joint ν I).toMeasure (fun p => mark T e c p ^ 2) (markCost a B c n) := by
  let F (p : Sample I) (k : Fin n) := |output T.signal p (e k)| ^ (n * 4)
  have hs := MeanAbs.sum (u := F) fun k => output_moment ht ha hB (e k) (n * 4)
  have h₁ := (integrable_const (1 : ℝ)).add hs.integrable
  have h₂ := (h₁.add (integrable_const (|c| ^ 4))).const_mul (8 : ℝ)
  have hm := (measurable_mark ht e c).pow_const 2
  have hi := h₂.mono_nonneg (hm.pow_const 2).aestronglyMeasurable
    (.of_forall fun _ => sq_nonneg _) (.of_forall (mark_bound T e c))
  refine ⟨hm, hi, (integral_mono hi h₂ (mark_bound T e c)).trans ?_⟩
  rw [integral_const_mul, integral_add' h₁ (integrable_const _),
    integral_add' (integrable_const _) hs.integrable, integral_const, integral_const,
    probReal_univ, one_smul, one_smul]
  have hh := (le_abs_self _).trans hs.estimate
  rw [Fintype.card_fin] at hh
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hh) le_rfl) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report
end
