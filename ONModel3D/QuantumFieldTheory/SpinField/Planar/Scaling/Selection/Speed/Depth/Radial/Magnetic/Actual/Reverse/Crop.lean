module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Test.Spatial
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity

/-! A finite prediction row acts on every cylinder by fixing the
letters off its panel. This retains its spatial cost without a factor
depending on the size of the panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse

open Finset Reference Meet.Reading
open scoped Classical

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    {s n a k : ℕ} {B : ℝ}

def crop (s : ℕ) : Actual.Test.Space A →L[ℝ] Test A s :=
  ContinuousLinearMap.pi fun x =>
    (ContinuousMap.evalCLM ℝ (Actual.Test.fill (box s) x)).comp Actual.Test.read

def extend : Row A s →ₗ[ℝ] Actual.Test.Dual A where
  toFun F := F.toContinuousLinearMap.comp (crop s)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

theorem extend_apply (F : Row A s) (f : Actual.Test.Space A) :
    extend F f = F (crop s f) := rfl

theorem crop_one : crop s (Actual.Test.tests A).one = 1 := rfl

theorem crop_expand (S : Finset Site) (f : (↥S → A) → ℝ) (x : Recovery.Letter.Word A s) :
    crop s ((Actual.Test.tests A).expand S f) x =
      f (S.restrict (Actual.Test.fill (box s) x)) := by
  change Actual.Test.read _ _ = _
  rw [Actual.Test.read_expand,Tests.expand,ContinuousMap.sum_apply]
  simp only [Meet.Correction.Universal.tests,ContinuousMap.smul_apply,smul_eq_mul,
    Meet.Correction.Universal.value,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true]

theorem crop_local (h : n ≤ s) (f : Test A n) :
    crop s ((Actual.Test.tests A).expand (box n) f) = lift h f := by
  funext x
  rw [crop_expand]
  apply congrArg f
  funext i
  exact dite_eq_left (Critical.Cut.box_subset h i.property)

theorem cube_bound (n : ℕ) : cubes.box n ⊆ box n := by
  cases n with
  | zero => exact empty_subset _
  | succ n => exact Critical.Cut.box_subset (Nat.le_succ n)

theorem crop_lift {S : Finset Site} (h : S ⊆ box n) (hn : n ≤ s) (f : (↥S → A) → ℝ) :
    crop s ((Actual.Test.tests A).expand S f) = lift hn (f ∘ project h) := by
  rw [Tests.expand_refine _ h]
  exact crop_local hn _

variable [MeasurableSpace A] [MeasurableSingletonClass A] {p : Letters A} {F : Row A s}

theorem Cost.spatial (h : Cost p k a B F) (hB : 0 ≤ B) :
    Actual.Test.Spatial (extend F) a B := by
  refine Actual.Test.Spatial.of_unit hB fun n f hf => ?_
  rw [extend_apply]
  rcases le_total n s with hn | hn
  · rw [crop_lift (cube_bound n) hn]
    exact (h.bound n hn _).trans (mul_le_of_le_one_right (by positivity)
      (normAt_bound p k zero_le_one fun x => hf _))
  refine (h.bound s le_rfl (crop s ((Actual.Test.tests A).expand (cubes.box n) f))).trans ((mul_le_of_le_one_right (by positivity)
    (normAt_bound p k zero_le_one ?_)).trans ?_)
  · intro x
    rw [crop_expand]
    exact hf _
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add_right (Nat.cast_le.mpr hn) _) _) hB

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse
end
