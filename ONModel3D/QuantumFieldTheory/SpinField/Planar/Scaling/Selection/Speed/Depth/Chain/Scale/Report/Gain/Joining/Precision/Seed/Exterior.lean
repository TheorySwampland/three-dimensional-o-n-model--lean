module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Reading

/-! Exterior tests can couple all microscopic sites. They act on
the entire function of the actual child word, before that word
is summed out against its marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Finset

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]


open UniqueCFT.Report (Law)
open Lift (push)
open scoped Classical

variable {W A : Type} [Fintype W] [Fintype A]
    (K : W → Law A) (p : Law A) (q : W → G) (f : W → V →L[ℝ] ℝ) (J : V →L[ℝ] G)

theorem exterior (O : G →L[ℝ] ℝ) (v : V)
    (h : ∑ w, O (q w) * f w v = O (J v)) (a : A)
    (R : (W → ℝ) →ₗ[ℝ] ℝ) (ho : ∀ w, O (q w) = R (Pi.single w 1)) :
    O (push K q a + column K p q f J a v) =
      R (fun w => (1 + f w v) * (K w).mass a) := by
  let g := fun w => (1 + f w v) * (K w).mass a
  have he : ∑ w, g w • (Pi.single w 1 : W → ℝ) = g := by
    funext x
    rw [Finset.sum_apply,sum_eq_single_of_mem x (mem_univ _)]
    · simp
    intro w _ hw
    simp only [Pi.smul_apply,Pi.single_eq_of_ne hw.symm,smul_zero]
  rw [reading _ _ _ _ _ _ _ h]
  refine Eq.trans ?_ (congrArg R he)
  rw [map_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [map_smul,smul_eq_mul,ho,mul_assoc,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
