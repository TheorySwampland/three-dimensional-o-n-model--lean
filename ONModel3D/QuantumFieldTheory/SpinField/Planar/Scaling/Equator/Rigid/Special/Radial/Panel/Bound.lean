module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Vertical.Slab
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder.Shape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common coefficient estimate on a compact cylinder. Turning
the stress changes the order of the indices but preserves the norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel

open QFTInfra.Foundation NonGaussian Critical MeasureTheory Filter Metric
open Equator.Loop.Time.Light.Plane (Hilbert nested_le)
open Axis.Purity.Insert (Grid Column)
open Planar.Recovery.Plane.Cone.Physical (translation)
open scoped Topology InnerProductSpace ComplexConjugate

attribute [-instance] WithCStarModule.instCStarModuleComplex

theorem price {V : Point 2 → Point 2} {s : ℝ} (hV : Continuous V) (hs : 0 < s) :
    ∃ C > (0:ℝ), ∀ y : Point 2, ‖y‖ ≤ 5*s → ∀ (f : Fin 3 → ℂ) (M : ℝ),
      (∀ j, ‖f j‖ ≤ M) → ‖∑ j, V y j • conj (f j)‖ ≤ C*M := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Point 2) (5*s)).exists_bound_of_continuousOn
    hV.continuousOn
  refine ⟨3*|B|+s,by positivity,fun y hy f M hm => ?_⟩
  have hM := (norm_nonneg _).trans (hm 0)
  have hv := (hB y (mem_closedBall_zero_iff.mpr hy)).trans (le_abs_self _)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => |B| * M) fun j _ => ?_).trans ?_)
  · rw [norm_smul,Complex.norm_conj]
    exact mul_le_mul ((norm_le_pi_norm (V y) j).trans hv) (hm j) (norm_nonneg _) (abs_nonneg _)
  · norm_num [Finset.sum_const,nsmul_eq_mul]
    linarith only [mul_nonneg hs.le hM]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} {g : Grid hν u t}
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (X : Column g)

local notation "H" => Hilbert hν (nested_le u hW) g.tends
local notation "R" => travel (translation hν hW g.tends)

open Axis.Purity.Insert.Rotation (cellValue π sign)

theorem element_norm (i j : Fin 3) (t a b : ℝ) (z : ℂ) (w x : H) :
    ‖Opening.element hW X i j (Cylinder.point t z) a b w x‖ =
      ‖⟪R (0,-z) w,cellValue hW X (π j) (π i) a b (R (0,-z) x)⟫_ℂ‖ := by
  have hsign (i : Fin 3) : |sign i| = 1 := by
    unfold sign
    split <;> simp
  rw [Opening.element,show Opening.lateral (Cylinder.point t z) = z by rfl,
    _root_.smul_apply,← Complex.coe_smul,inner_smul_right,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_mul,hsign,hsign,one_mul,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel
end
