module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Column


/-! The inserted jet is a linear input. Its operator bound is
independent of the moving point in the window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Point

open MeasureTheory Network Network.Flow Module
open UniqueCFT.Rigidity.Arc (Jet)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ A : Type} {F : Network.Flow.Frame κ} {u q v s : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a : Spacing}


variable (h : Window F q u k S a) (η : Wide) (hA : 1 ≤ F.protect) (hq : q < 1/2)
    (W : Fin k → Values n (Mass F q))

def tail (σ : Fin (k+1) → Index n) (i : Fin k) := W i (σ i.succ)

def head (y : S) (σ : Fin (k+1) → Index n) : Mass F q →L[ℝ] Mass F u :=
  ((h.layout y).product η hA hq).toContinuousLinearMap (Fin.cons 0 (tail W σ)) 0

def pointMap (y : S) : Values n (Mass F q) →L[ℝ] Values n (Mass F u) :=
  ContinuousLinearMap.pi fun i => ∑ σ : Fin (k+1) → Index n,
    component i (factor σ) • (head h η hA hq W y σ).comp (ContinuousLinearMap.proj (σ 0))

theorem head_eq (y : S) (σ : Fin (k+1) → Index n) (V : Values n (Mass F q)) :
    head h η hA hq W y σ (V (σ 0)) = (h.layout y).product η hA hq
      (fun i => (Fin.cons V W : Fin (k+1) → Values n (Mass F q)) i (σ i)) := by
  unfold head
  rw [ContinuousMultilinearMap.toContinuousLinearMap_apply]
  refine congrArg _ (funext fun i => ?_)
  cases i using Fin.cases with
  | zero => rw [Function.update_self]; rfl
  | succ i => rw [Function.update_of_ne i.succ_ne_zero]; rfl

theorem pointMap_apply (y : S) (V : Values n (Mass F q)) :
    pointMap h η hA hq W y V = h.atPoint η hA hq V W y := by
  funext i
  simp only [pointMap,ContinuousLinearMap.pi_apply,_root_.sum_apply,_root_.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,head_eq,
    Window.atPoint,multiply]

def limit (i : Index n) :=
  ∑ σ : Fin (k+1) → Index n,
    ‖component i (factor σ)‖ * (tariff F h.scales η.val * ∏ j, ‖tail W σ j‖)

theorem point_bound (y : S) (V : Values n (Mass F q)) (i : Index n) :
    ‖h.atPoint η hA hq V W y i‖ ≤ limit h η W i * ‖V‖ := by
  unfold limit Window.atPoint multiply
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [norm_smul,mul_assoc]
  refine mul_le_mul_of_nonneg_left (((h.layout y).product_bound η hA hq _).trans ?_)
    (norm_nonneg _)
  rw [h.motion.cost,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,tail]
  rw [mul_comm ‖V (σ 0)‖,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm V _) (Finset.prod_nonneg fun _ _ =>
      norm_nonneg _)) (tariff_pos _ _ _).le

theorem uniform : ∃ C ≥ (0:ℝ), ∀ y : S, ‖pointMap h η hA hq W y‖ ≤ C := by
  have hp (i : Index n) : 0 ≤ limit h η W i :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _)
      (mul_nonneg (tariff_pos _ _ _).le (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  have hh : 0 ≤ ∑ i, limit h η W i := Finset.sum_nonneg fun i _ => hp i
  refine ⟨_,hh,fun y => ContinuousLinearMap.opNorm_le_bound _ hh fun V => ?_⟩
  rw [pointMap_apply]
  exact (pi_norm_le_iff_of_nonneg (mul_nonneg hh (norm_nonneg _))).mpr fun i =>
    (point_bound h η hA hq W y V i).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)) (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Point
end
