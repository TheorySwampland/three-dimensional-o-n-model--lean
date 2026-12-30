module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Slot.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure.Tuple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Push
public import Mathlib.Analysis.Analytic.CPolynomial
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Positivity

/-! The local product is the image of the finite product functional.
The ratio of the output price to the input prices gives exact
juxtaposition on unnormalized atoms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Placement.Layout

open MeasureTheory Network Network.Flow
open Network.Flow.Slot (Mass Local point price price_pos)

variable {κ : Type} {F : Frame κ} {u v : ℝ} {n : ℕ}
    (L : Layout F u v n) (η : Wide) (hA : 1 ≤ F.protect) (hu : u < 1/2)

def move : N (Fin n → Local F u) →L[ℝ] Mass F v :=
  N.push L.assemble (fun x => L.ratio x η.val) L.measurable_assemble (L.measurable_ratio _)
    (L.cost_pos _).le (fun x => L.ratio_le x hA hu η.nonneg)

theorem norm_move_le : ‖L.move η hA hu‖ ≤ L.cost η.val :=
  N.norm_push_le _ _ _ _ _ _

def product : Mass F u [×n]→L[ℝ] Mass F v :=
  (L.move η hA hu).compContinuousMultilinearMap (N.tensor (Local F u) n)

theorem norm_product_le : ‖L.product η hA hu‖ ≤ L.cost η.val := by
  refine ((L.move η hA hu).norm_compContinuousMultilinearMap_le _).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) (N.norm_tensor_le _ _)).trans
    (L.norm_move_le η hA hu)

theorem product_bound (y : Fin n → Mass F u) :
    ‖L.product η hA hu y‖ ≤ L.cost η.val * ∏ i, ‖y i‖ :=
  ((L.product η hA hu).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (L.norm_product_le η hA hu) (Finset.prod_nonneg fun _ _ =>
      norm_nonneg _))

theorem product_point (x : Fin n → Local F u) :
    L.product η hA hu (fun i => point η (x i)) = point η (L.assemble x) := by
  rw [show (fun i => point η (x i)) =
    (fun i => price F η.val (x i).val • N.dirac (x i)) from rfl,
    (L.product η hA hu).map_smul_univ (fun i => price F η.val (x i).val)
      (fun i => N.dirac (x i))]
  change _ • L.move η hA hu (N.tensor _ n (fun i => N.dirac (x i))) = _
  rw [N.tensor_dirac,move,N.push_dirac,smul_smul,ratio,point]
  exact congrArg (fun c : ℝ => c • N.dirac (L.assemble x))
    (mul_div_cancel₀ _ (Finset.prod_pos fun i _ => price_pos F η.val (x i).val).ne')

theorem analytic_product {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {p : Fin n → X → Mass F u} (hp : ∀ i, AnalyticAt ℝ (p i) x) :
    AnalyticAt ℝ (fun z => L.product η hA hu (fun i => p i z)) x :=
  (L.product η hA hu).analyticAt.comp (AnalyticAt.pi hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Placement.Layout
end
