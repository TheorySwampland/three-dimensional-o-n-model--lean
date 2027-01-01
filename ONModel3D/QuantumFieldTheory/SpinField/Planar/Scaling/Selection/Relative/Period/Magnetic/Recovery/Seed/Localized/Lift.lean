module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Multiply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Exterior
import Mathlib.Tactic.Linarith

/-! The finite jet of a layout product is multilinear with norm controlled by the same layout cost times a constant depending on order and arity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Filter Finset
open scoped Topology Classical

open UniqueCFT.Rigidity.Arc (Jet)
open Recovery.Local (multiply)
variable {n k : ℕ} {X Y I : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open Module

def lift (n : ℕ) (f : ContinuousMultilinearMap ℝ (fun _ : Fin k => X) Y) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => Values n X) (Values n Y) :=
  ContinuousMultilinearMap.pi fun i => ∑ σ : Fin k → Index n,
    component i (Local.factor σ) • f.compContinuousLinearMap
      (fun j => ContinuousLinearMap.proj (σ j))

theorem lift_apply (f : ContinuousMultilinearMap ℝ (fun _ : Fin k => X) Y)
    (x : Fin k → Values n X) : lift n f x = multiply n f x := by
  funext i
  simp only [lift,multiply,ContinuousMultilinearMap.pi_apply,
    _root_.sum_apply,_root_.smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,ContinuousLinearMap.proj_apply]

def toll (n k : ℕ) : ℝ :=
  ∑ i : Index n, ∑ σ : Fin k → Index n, ‖component i (Local.factor σ)‖

theorem toll_nonneg (n k) : 0 ≤ toll n k :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _

theorem lift_bound (n : ℕ) (f : ContinuousMultilinearMap ℝ (fun _ : Fin k => X) Y) :
    ‖lift n f‖ ≤ toll n k * ‖f‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg (toll_nonneg _ _) (norm_nonneg _)) (fun x => ?_)
  rw [lift_apply,mul_assoc]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (toll_nonneg _ _) (mul_nonneg
    (norm_nonneg _) (prod_nonneg fun _ _ => norm_nonneg _)))).mpr (fun i => ?_)
  have hi : (∑ σ : Fin k → Index n, ‖component i (Local.factor σ)‖) ≤ toll n k :=
    single_le_sum (f := fun l : Index n =>
      ∑ σ : Fin k → Index n, ‖component l (Local.factor σ)‖)
      (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hi
    (mul_nonneg (norm_nonneg _) (prod_nonneg fun _ _ => norm_nonneg _)))
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun σ _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left
    (f.le_opNorm_mul_prod_of_le (fun j => norm_le_pi_norm (x j) (σ j))) (norm_nonneg _)

def scan (f : ContinuousMultilinearMap ℝ (fun _ : Fin (k+1) => X) Y)
    (T : Values n (Y →L[ℝ] ℝ)) (U : Fin k → Values n X)
    (L : Dual ℝ (Jet ℂ n)) : Values n X →L[ℝ] ℝ :=
  (Recovery.probe T L).comp
    ((lift n f).toContinuousLinearMap (Fin.cons 0 U) 0)

theorem scan_apply (f : ContinuousMultilinearMap ℝ (fun _ : Fin (k+1) => X) Y)
    (T : Values n (Y →L[ℝ] ℝ)) (U : Fin k → Values n X)
    (L : Dual ℝ (Jet ℂ n)) (v : Values n X) :
    scan f T U L v = L (pair T (multiply n f (Fin.cons v U))) := by
  rw [scan,ContinuousLinearMap.comp_apply,Recovery.probe_apply,
    ContinuousMultilinearMap.toContinuousLinearMap_apply,lift_apply]
  have he : Function.update (Fin.cons 0 U : Fin (k+1) → Values n X) 0 v = Fin.cons v U := by
    funext i
    cases i using Fin.cases with
    | zero => rw [Function.update_self]; rfl
    | succ i => rw [Function.update_of_ne i.succ_ne_zero]; rfl
  rw [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
