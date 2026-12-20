module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Model
import Mathlib.Analysis.Calculus.MeanValue

/-! Site-dependent rotations in the source plane and their action on
the two projections, ising-ii/center.md, lines 20–35, and os/vector/shell.md,
lines 29–44. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity

open PhaseDiagram LeeYang
open PhaseDiagram.Length (pole_apply inner_pole)

variable {I : Type*} {N : ℕ+} {a j k : Fin N}

theorem turn_apply (a j : Fin N) (r : I → ℝ) (t : ℝ) (σ : I → Spin N) (i : I) :
    (turn a j r t σ i).val = (generator a j).rotation (t * r i) (σ i).val := rfl

theorem turn_zero (a j : Fin N) (r : I → ℝ) (σ : I → Spin N) : turn a j r 0 σ = σ := by
  funext i
  apply Subtype.ext
  rw [turn_apply, zero_mul, Infrared.Generator.rotation_zero_apply]

theorem continuous_turn (a j : Fin N) (r : I → ℝ) :
    Continuous (Function.uncurry (turn a j r)) := by
  refine continuous_pi fun i => ?_
  have h : Continuous (fun p : ℝ × (I → Spin N) => (p.1 * r i, (p.2 i).val)) :=
    (continuous_fst.mul continuous_const).prodMk
      (continuous_subtypeVal.comp ((continuous_apply i).comp continuous_snd))
  exact ((generator a j).continuous_rotation.comp h).subtype_mk
    (fun p => (turn a j r p.1 p.2 i).property)

theorem hasDerivAt_turn (a j : Fin N) (r : I → ℝ) (t : ℝ) (σ : I → Spin N) (i : I) :
    HasDerivAt (fun z => (turn a j r z σ i).val)
      (r i • (generator a j).op (turn a j r t σ i).val) t := by
  have h := ((generator a j).hasDerivAt_rotation (t * r i) (σ i).val).scomp t
    ((hasDerivAt_id' t).mul_const (r i))
  simpa only [Function.comp_def, one_mul, turn_apply] using h

theorem hasDerivAt_turn_coord (a j k : Fin N) (r : I → ℝ) (t : ℝ) (σ : I → Spin N) (i : I) :
    HasDerivAt (fun z => (turn a j r z σ i).val k)
      (r i * (generator a j).op (turn a j r t σ i).val k) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_turn a j r t σ i)

theorem turn_other (hka : k ≠ a) (hkj : k ≠ j) (r : I → ℝ) (t : ℝ) (σ : I → Spin N)
    (i : I) : (turn a j r t σ i).val k = (σ i).val k := by
  have hd (s : ℝ) : HasDerivAt (fun z => (turn a j r z σ i).val k) 0 s := by
    refine (hasDerivAt_turn_coord a j k r s σ i).congr_deriv ?_
    simp [generator, Infrared.planeGenerator_apply, pole_apply, hka, hkj]
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)
    t 0
  simpa only [turn_zero] using he

variable [Fintype I]

theorem changes_projection (haj : a ≠ j) (r f : I → ℝ) :
    Changes a j r (projection f j) (projection (fun i => r i * f i) a) := by
  intro t σ
  unfold projection
  refine HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    ((hasDerivAt_turn_coord a j j r t σ i).const_mul (f i)).congr_deriv ?_
  simp [generator, Infrared.planeGenerator_apply, inner_pole, pole_apply, haj.symm,
    mul_assoc, mul_left_comm]

theorem changes_transverse (haj : a ≠ j) (r f : I → ℝ) :
    Changes a j r (projection f a) (fun σ => -projection (fun i => r i * f i) j σ) := by
  intro t σ
  simp only [projection, ← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    ((hasDerivAt_turn_coord a j a r t σ i).const_mul (f i)).congr_deriv ?_
  simp [generator, Infrared.planeGenerator_apply, inner_pole, pole_apply, haj,
    mul_assoc, mul_left_comm]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity
