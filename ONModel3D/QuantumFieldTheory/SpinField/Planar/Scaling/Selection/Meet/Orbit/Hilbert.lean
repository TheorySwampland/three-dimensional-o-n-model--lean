module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Marginal
import Mathlib.Tactic.Linarith

/-! The actual indicator tests in the real L² space of a letter law.
The identity realization avoids any choice of versions for predictors
living in that space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading

open Reference Finset MeasureTheory
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

abbrev Hilbert (q : Letters A) := Lp ℝ 2 q.toMeasure

namespace Hilbert

variable (q : Letters A) {S T : Finset Site}

theorem sum_pair (h : S ⊆ T) (x : ↥S → A) {V : Set (Site → A)} (hv : MeasurableSet V) :
    ⟪∑ y : ↥T → A with project h y = x, mark q (measurable_event T y),mark q hv⟫ =
      ⟪mark q (measurable_event S x),mark q hv⟫ := by
  rw [sum_inner]
  have he := fiber (q.toMeasure.restrict V) h x
  simp_rw [measureReal_restrict_apply (measurable_event _ _)] at he
  simpa only [overlap] using he

theorem split (h : S ⊆ T) (x : ↥S → A) :
    mark q (measurable_event S x) =
      ∑ y : ↥T → A with project h y = x, mark q (measurable_event T y) := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_right,inner_sub_left,sum_pair q h,sub_self,inner_sum]
  rw [sum_eq_zero (fun y _ => by rw [inner_sub_left,sum_pair q h,sub_self]),sub_zero]

def tests : Tests A (Hilbert q) where
  one := mark q MeasurableSet.univ
  word S x := mark q (measurable_event S x)
  split _ _ := split q

def sample (hp : ∀ S x, 0 < entries q S x) : Sample (tests q) q where
  embed := ContinuousLinearMap.id ℝ _
  one := rfl
  word _ _ := rfl
  positive := hp

theorem law_bound (hp : ∀ S x, 0 < entries q S x) (f : Hilbert q) :
    |(sample q hp).law f| ≤ ‖f‖ := by
  rw [← Real.norm_eq_abs]
  exact ((sample q hp).law.le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg _) ((sample q hp).norm_law.trans
      (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Hilbert q))))

end Hilbert

namespace Sample

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Tests A E}
    {q : Letters A} (Q : Sample B q)

theorem pythagoras (S : Finset Site) (f : E) :
    ‖Q.embed (Q.localize S f) - Q.embed f‖ ^ 2 =
      ‖Q.embed f‖^2 - ‖Q.embed (Q.localize S f)‖^2 := by
  rw [Q.localize_apply]
  have he := Q.orthogonal S (fun x => Q.average S x f) f
  change ⟪Q.embed (Q.projection S f),Q.embed (f - Q.projection S f)⟫ = 0 at he
  rw [map_sub,inner_sub_right,real_inner_self_eq_norm_sq] at he
  rw [norm_sub_sq_real]
  linarith only [he]

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading
