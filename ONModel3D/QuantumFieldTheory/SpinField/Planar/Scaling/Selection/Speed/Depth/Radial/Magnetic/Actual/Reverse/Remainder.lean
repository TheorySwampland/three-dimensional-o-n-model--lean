module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse.Crop
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The part of the variation outside the prediction panel costs
one additional power of the test radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse

open Finset Reference Meet.Reading
open scoped Classical

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    {s n a k : ℕ} {B D : ℝ}

def panelAt (s : ℕ) (d : Actual.Test.Dual A) : Row A s :=
  (Actual.Test.block d (s+1)).toLinearMap

theorem panelAt_apply (s : ℕ) (d : Actual.Test.Dual A) (f : Test A s) :
    panelAt s d f = d ((Actual.Test.tests A).expand (box s) f) :=
  Actual.Test.block_apply d (s+1) f

theorem panelAt_extend (F : Row A s) : panelAt s (extend F) = F := by
  apply LinearMap.ext
  intro f
  rw [panelAt_apply,extend_apply,crop_local le_rfl,lift_self]

theorem panel_error {d : Actual.Test.Dual A} (h : ∀ (S : Finset Site) (f : (↥S → A) → ℝ),
    (∀ x, |f x| ≤ 1) → |d ((Actual.Test.tests A).expand S f)| ≤ D)
    (hD : 0 ≤ D) (a s : ℕ) :
    Actual.Test.Spatial (d - extend (panelAt s d)) (a+1) (2*D/(1+s)) := by
  refine Actual.Test.Spatial.of_unit (by positivity) fun n f hf => ?_
  rw [_root_.sub_apply,extend_apply,panelAt_apply]
  rcases le_total n s with hn | hn
  · have hs := (cube_bound n).trans (Critical.Cut.box_subset hn)
    rw [crop_lift hs le_rfl,lift_self,← Tests.expand_refine,sub_self,abs_zero]
    positivity
  refine (abs_sub _ _).trans ((add_le_add (h _ _ hf) (h _ _ ?_)).trans ?_)
  · intro x
    rw [crop_expand]
    exact hf _
  rw [← two_mul]
  refine le_trans (le_of_eq (div_mul_cancel₀ (2*D) (by positivity : (1+(s:ℝ)) ≠ 0)).symm) ?_
  exact mul_le_mul_of_nonneg_left ((add_le_add_right (Nat.cast_le.mpr hn) 1).trans
    (le_self_pow₀ (by simp) (by omega))) (by positivity)

variable [MeasurableSpace A] [BorelSpace A] {p q : Letters A} {F : Row A s}

theorem read_unit (hp : ∀ S x, 0 < entries p S x) (S : Finset Site)
    (f : (↥S → A) → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |(Actual.Test.sample p hp).law ((Actual.Test.tests A).expand S f)| ≤ 1 := by
  refine (Hilbert.law_bound p hp _).trans ((Actual.Test.embed_bound hp _).trans ?_)
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  intro z
  rw [Actual.Test.read_expand,Tests.expand,ContinuousMap.sum_apply,Real.norm_eq_abs]
  simp only [Meet.Correction.Universal.tests,ContinuousMap.smul_apply,smul_eq_mul,
    Meet.Correction.Universal.value,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true]
  exact hf _

theorem remainder (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    (hB : 0 ≤ B)
    (h : Cost q k a B
      (panelAt s ((Actual.Test.sample p hp).law - (Actual.Test.sample q hq).law) - F)) :
    Actual.Test.Spatial
      ((Actual.Test.sample p hp).law - (Actual.Test.sample q hq).law - extend F)
      (a+1) (4/(1+s)+B) := by
  let d := (Actual.Test.sample p hp).law - (Actual.Test.sample q hq).law
  have he : Actual.Test.Spatial (d - extend (panelAt s d)) (a+1) (4/(1+s)) := by
    rw [show (4:ℝ) = 2*2 by norm_num]
    refine panel_error ?_ (by norm_num) a s
    intro S f hf
    rw [show d = _ - _ from rfl,_root_.sub_apply]
    exact (abs_sub _ _).trans ((add_le_add (read_unit hp S f hf)
      (read_unit hq S f hf)).trans_eq (by norm_num))
  have hr := (h.mono hB le_rfl (Nat.le_succ a) le_rfl).spatial hB
  change Actual.Test.Spatial (d - extend F) _ _
  rw [show d - extend F = d - extend (panelAt s d) - -extend (panelAt s d - F) by
    rw [map_sub,sub_neg_eq_add,sub_add_sub_cancel]]
  apply he.sub
  intro n
  change ‖-Actual.Test.block (extend (panelAt s d - F)) n‖ ≤ _
  rw [norm_neg]
  exact hr n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse
end
