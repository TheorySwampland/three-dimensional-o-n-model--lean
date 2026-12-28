module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Regular.Extension

/-! A fixed regularization makes every letter probability
globally differentiable with a common Lipschitz bound on its
derivative, for every twice continuously differentiable reader. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize

open UniqueCFT.Report (Law)
open Regular (Input extension recover constant smooth restriction)

variable {I A : Type} [Fintype I] [Fintype A] {t : ℝ}
  {T : (I → ℝ) → Law A}

theorem regular_entry (J : Type) [Fintype J] (ht : 0 < t)
    {f : (I → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    ∃ C : ℝ, 0 ≤ C ∧ Differentiable ℝ (fun x : Slot I J → ℝ => f (read t x)) ∧
      ∀ x y : Slot I J → ℝ,
      ‖fderiv ℝ (fun z => f (read t z)) x - fderiv ℝ (fun z => f (read t z)) y‖ ≤
        C * ‖x-y‖ := by
  let F : Input I J → ℝ := fun x => f (extension t x)
  have h (s : ℝ) (hs : 0 < s) (x : Input I J) : F (s • x) = F x :=
    congrArg f (constant t hs x)
  have hc (x : Input I J) (hx : x ≠ 0) : ContDiffAt ℝ 2 F x :=
    hf.contDiffAt.comp x (smooth ht x hx)
  simpa only [F,recover] using restriction h hc

theorem regular (J : Type) [Fintype J] (ht : 0 < t)
    (hT : ∀ a, ContDiff ℝ 2 (fun x => (T x).mass a)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a, Differentiable ℝ (fun x => (table J t T x).mass a) ∧
      ∀ x y, ‖fderiv ℝ (fun z => (table J t T z).mass a) x -
        fderiv ℝ (fun z => (table J t T z).mass a) y‖ ≤ L * ‖x-y‖ := by
  choose C hC hd h using fun a => regular_entry J ht (hT a)
  refine ⟨∑ a, C a,Finset.sum_nonneg (fun _ _ => hC _),fun a => ⟨hd a,fun x y => ?_⟩⟩
  exact (h a x y).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := C) (fun _ _ => hC _) (Finset.mem_univ a)) (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize
