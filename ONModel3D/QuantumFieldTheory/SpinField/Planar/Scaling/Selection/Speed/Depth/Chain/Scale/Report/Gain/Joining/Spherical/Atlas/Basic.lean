module

public import ONModel3D.QuantumFieldTheory.Infrastructure.Foundation.Euclidean
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! Euclidean coordinates for the unit three-sphere. The default
chart starts at the fourth coordinate vector and its tangent
coordinate has the physical Euclidean radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open WithLp Matrix
open scoped RealInnerProductSpace ContDiff Topology Classical


abbrev Space := EuclideanSpace ℝ (Fin 4)

def north : Space := toLp 2 ![0,0,0,1]

def flat (x : Point 2) : Space := toLp 2 ![x 0,x 1,x 2,0]

def unit (x : Point 2) : ℝ := 4 / (4 + radius x ^ 2)

def stereo (x : Point 2) : Space := unit x • flat x + (2 * unit x - 1) • north

def swing (z : Space) : Space ≃ₗᵢ[ℝ] Space := Submodule.reflection (ℝ ∙ (north - z))ᗮ

def chart (z : Space) (x : Point 2) : Space := swing z (stereo x)

def coord (z p : Space) : Point 2 :=
  fun i => 2 * swing z p i.castSucc / (1 + swing z p 3)

def change (z w : Space) (x : Point 2) := coord w (chart z x)

def openDomain (z w : Space) := {x | chart z x ≠ -w}

theorem north_norm : ‖north‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_four]
  norm_num [north]

theorem swing_involutive (z : Space) : Function.Involutive (swing z) :=
  Submodule.reflection_involutive _

theorem swing_north {z : Space} (hz : ‖z‖ = 1) : swing z north = z :=
  Submodule.reflection_sub (north_norm.trans hz.symm)

theorem swing_self (p : Space) : swing north p = p := by
  simp [swing,Submodule.reflection_eq_self_iff]

theorem radius_sq (x : Point 2) : radius x ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [radius,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),Fin.sum_univ_three]

theorem unit_pos (x : Point 2) : 0 < unit x := by unfold unit; positivity

theorem unit_le (x : Point 2) : unit x ≤ 1 :=
  (div_le_one (by positivity : 0 < 4 + radius x ^ 2)).mpr (le_add_of_nonneg_right (sq_nonneg _))

theorem unit_eq (x : Point 2) : unit x * (4 + radius x ^ 2) = 4 :=
  div_mul_cancel₀ _ (by positivity : 4 + radius x ^ 2 ≠ 0)

theorem stereo_apply (x : Point 2) (i : Fin 3) : stereo x i.castSucc = unit x * x i := by
  fin_cases i <;> simp [stereo,flat,north]

theorem stereo_last (x : Point 2) : stereo x 3 = 2 * unit x - 1 := by
  simp [stereo,flat,north]

theorem chart_zero {z : Space} (hz : ‖z‖ = 1) : chart z 0 = z := by
  have h : stereo 0 = north := by
    ext i
    fin_cases i <;> norm_num [stereo,north,unit,radius,flat]
  exact (congrArg (swing z) h).trans (swing_north hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
