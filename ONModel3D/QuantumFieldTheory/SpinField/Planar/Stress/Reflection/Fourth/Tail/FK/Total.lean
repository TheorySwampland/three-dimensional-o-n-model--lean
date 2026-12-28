module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.FK.Average

/-!
# One crossing on a prescribed history

Both coordinates of the planar spin remain integrated. The history
fixes only the outer bonds of the selected coordinate and precludes
open bonds from a previously inspected cluster to a free site.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail.FK

open Critical.AxialComparison Uncolored.Tail
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open scoped unitInterval
open Classical

open Filter MeasureTheory Construction.WallGate.Angle

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {x y : E → V} {J : E → ℝ} {M S T : Finset V} {C : ℝ}

def total (x y : E → V) (J : E → ℝ) (P : (E → Bool) → Prop) :=
  ∫ u, ∑ c, signPartition x y J (otherBlock u) *
    ∑ b, if P b then weight x y J u c b else 0 ∂Measure.pi fun _ => amplitudePrior

theorem total_split (R : E → Prop) [DecidablePred R] (P : (E → Bool) → Prop) :
    total x y J P = ∑ d, test x y J (inner R J) (outer R J) d
      (fun b => P (splice R b d)) := by
  have hi (d : E → Bool) (_ : d ∈ Finset.univ) :
      Integrable (fun u => ∑ c, read x y J (inner R J) (outer R J) d
        (fun b => P (splice R b d)) u c) (Measure.pi fun _ => amplitudePrior) :=
    (continuous_finsetSum _ fun c _ => continuous_read _ _ _ _ _ _ _ c).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  unfold total test
  rw [← integral_finsetSum _ hi]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [Finset.sum_comm (s := (Finset.univ : Finset (E → Bool)))]
  refine Finset.sum_congr rfl fun c _ => ?_
  have he := split_sum (R := R) x y J u c (fun b => if P b then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at he
  simp only [read, mul_assoc, ← Finset.mul_sum, he]

variable {R : E → Prop} [DecidablePred R]

theorem total_le (hJ : 0 ≤ J) (hms : Disjoint M S) (hmt : Disjoint M T)
    (hst : Disjoint S T)
    (he : ∀ e, R e → x e ∈ M ∪ S ∪ T ∧ y e ∈ M ∪ S ∪ T)
    (hc : ∀ t : ℝ, 0 < t →
      cross x y (inner R J) (pinField S t) (pinField T t) ≤ C)
    {H P : (E → Bool) → Prop}
    (hs : ∀ b d, H (splice R b d) ↔ H d)
    (hseal : ∀ d, H d → Sealed x y (outer R J) M d)
    (hp : ∀ b d, H d → P (splice R b d) → blocked x y M T b) :
    total x y J (fun b => H b ∧ P b) ≤ 2 * C * total x y J H := by
  rw [total_split R, total_split R, Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  by_cases hd : H d
  · have h₁ := (hseal d hd).test_le (inner_nonneg hJ) (outer_nonneg hJ) (inner_le hJ)
      hms hmt hst (fun e hn => he e (of_not_not fun he' => hn (ite_eq_right he'))) hc
      (P := fun b => P (splice R b d)) (fun b => hp b d hd)
    simpa only [hs, hd, true_and] using h₁
  · simp only [hs, hd, false_and, test, read, ite_false, Finset.sum_const_zero,
      mul_zero, integral_zero, le_refl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail.FK
end
