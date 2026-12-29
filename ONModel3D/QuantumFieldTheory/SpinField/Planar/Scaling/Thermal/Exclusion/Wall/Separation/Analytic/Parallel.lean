module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Area

/-! Translate one distinguished point in the third coordinate using
a compactly supported cutoff. The gradient has only one nonzero
row. The resulting stress contraction uses three fixed entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel

open Filter MeasureTheory
open scoped Topology ContDiff
open QFTInfra.Foundation QFTInfra.CFT
open Delete.Exterior.Shell (cutoff cutoff_smooth region fraction axis_le gradient eval_le
  gradient_outside cutoff_zero)
open Delete.Exterior.Packing renaming sites → insertionSites

abbrev Marks := Slots (Point 2) (Fin 3)

def row (v : Fin 3 → ℝ) : Matrix3 := Matrix.of fun i j => if i = 2 then v j else 0

def observe (w : Fin 3 → ℝ) (j : Fin 3) : Matrix3 →ₗ[ℝ] ℝ where
  toFun M := ∑ i, w i * M i j
  map_add' M N := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' a M := by
    simp only [Matrix.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem row_formula (v w : Fin 3 → ℝ) (t : ℝ) (j : Fin 3) :
    observe w j (1+t • row v).adjugate =
      (1+t*v 2)*w j - (t*w 2)*v j := by
  fin_cases j <;>
    simp [observe,row,Fin.sum_univ_three,Matrix.adjugate_fin_three] <;> ring

def component (D : ℝ) (S : Finset (Point 2)) (y : Point 2) (j : Fin 3) :=
  -D * (fderiv ℝ (cutoff S) y) (axis j)

def matrix (D : ℝ) (y : Point 2) : Matrix3 := row (component D ∅ y)

def test (D : ℝ) : TensorRead (Point 2) (Fin 3) :=
  fun s y => observe (component D (insertionSites s) y)

theorem formula (D : ℝ) (s : Marks) (t : ℝ) (y : Point 2) (j : Fin 3) :
    transport (matrix D) (test D) s t y j =
      (1 + t*component D ∅ y 2) * component D (insertionSites s) y j -
        (t*component D (insertionSites s) y 2)*component D ∅ y j :=
  row_formula _ _ _ _

theorem regular (D : ℝ) (S : Finset (Point 2)) (j : Fin 3) :
    Continuous (fun y => component D S y j) := by
  have h := (cutoff_smooth S).continuous_fderiv (by simp)
  exact continuous_const.mul (h.clm_apply continuous_const)

theorem cost (D : ℝ) :
    ∃ B > (0:ℝ), ∀ (S : Finset (Point 2)) (y : Point 2) (j : Fin 3),
      |component D S y j| ≤ B := by
  obtain ⟨A,hA,ha⟩ := gradient (Point 2)
  refine ⟨|D| * A+1,by positivity,fun S y j => ?_⟩
  rw [component,abs_mul,abs_neg]
  have hh := eval_le (ha S y) (axis_le j)
  rw [mul_one] at hh
  exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans (le_add_of_nonneg_right zero_le_one)

theorem outside {y : Point 2} (h : y ∉ region (Point 2)) (D : ℝ) (s : Marks)
    (t : ℝ) (j : Fin 3) : transport (matrix D) (test D) s t y j = 0 := by
  simp [formula,component,gradient_outside h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel
end
