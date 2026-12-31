module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse.Remainder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Bound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Clip once on the common nested tower. Its finite restriction costs
one extra power of the radius, uniformly in the enclosing panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse

open Finset Reference Meet.Reading Meet.Clipping
open scoped Classical

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] {p q : Letters A}
    (Q : Sample (Actual.Test.tests A) q)
    {w : ℕ → ℝ} {C D : ℝ} {n s a : ℕ} (H : (Q.tower p cubes).Control w C)

omit [MeasurableSpace A] [BorelSpace A] in
theorem panelAt_lift (d : Actual.Test.Dual A) (hn : n ≤ s) (f : Test A n) :
    panelAt s d (lift hn f) = d ((Actual.Test.tests A).expand (box n) f) := by
  rw [panelAt_apply,Tests.expand_refine _ (Critical.Cut.box_subset hn)]
  rfl

omit [MeasurableSpace A] [BorelSpace A] in
theorem panelAt_one (d : Actual.Test.Dual A) (s : ℕ) :
    panelAt s d 1 = d (Actual.Test.tests A).one := by
  rw [panelAt_apply]
  apply congrArg d
  apply Actual.Test.injective
  ext z
  rw [Actual.Test.read_expand,Tests.expand,ContinuousMap.sum_apply,Actual.Test.read_one]
  simp only [Meet.Correction.Universal.tests,ContinuousMap.smul_apply,smul_eq_mul,
    Meet.Correction.Universal.value,Pi.one_apply,one_mul,sum_ite_eq,mem_univ,ite_true]
  rfl

theorem panel_norm (f : Test A n) :
    ‖Q.embed ((Actual.Test.tests A).expand (box n) f)‖ = normAt q 2 f := by
  rw [normAt_two]
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)).mp
  rw [Q.norm_expand]
  exact ((Hilbert.sample q Q.positive).norm_expand (box n) f).symm

theorem correction_piece (hD : 0 ≤ D)
    (h : ∀ j, ((Q.tower p cubes).law (j+1)).moment 2 ≤ ((1+(j:ℝ))^a*D)^2)
    (f : Actual.Test.Space A) (j : ℕ) :
    |(Q.tower p cubes).piece j f| ≤ 6*((1+(j:ℝ))^a*D)*‖Q.embed f‖ := by
  rw [Tower.piece_apply]
  refine (Meet.Clipping.bound _ (A := (1+(j:ℝ))^a*D) (by positivity) (h j) _).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simpa only [← Meet.Correction.expand_apply,map_zero,sub_zero] using
    Q.increment_le p cubes f j 0

theorem correction_cost (hD : 0 ≤ D)
    (h : ∀ j, ((Q.tower p cubes).law (j+1)).moment 2 ≤ ((1+(j:ℝ))^a*D)^2)
    (s : ℕ) : Cost q 2 (a+1) (6*D) (panelAt s H.correction) := by
  refine ⟨?_,fun n hn f => ?_⟩
  · rw [panelAt_one]
    exact H.constant fun m x _ => Q.average_one _ _
  rw [panelAt_lift _ hn]
  let g := (Actual.Test.tests A).expand (box n) f
  have hz (j) (hj : j ∉ range (n+1)) : (Q.tower p cubes).piece j g = 0 := by
    rw [Tower.piece_apply,value]
    refine sum_eq_zero fun x _ => ?_
    have he := Meet.Correction.increment_zero Q p cubes (N := n+1)
      (le_of_not_gt (mt mem_range.mpr hj)) f x
    exact mul_eq_zero_of_right _ he
  rw [H.apply,tsum_eq_sum hz]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ =>
    6*((1+(n:ℝ))^a*D)*‖Q.embed g‖) ?_).trans_eq ?_)
  · intro j hj
    have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
    refine (correction_piece Q hD h g j).trans ?_
    gcongr
  unfold g
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,panel_norm,pow_succ]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse
end
