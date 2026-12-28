module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Minimum.Field

/-! # Slopes of the enlarged doses

The derivative with respect to a common minimum is a sum of windows.
The coverage and overlap constants do not depend on the number of
selected sites or on the values of the other heights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Minimum

open MeasureTheory
open scoped ENNReal

open QFTInfra.Foundation StatisticalMechanics
open Root (embed nearest)

def slope (S : Finset Site) (x : Point 2) : ℝ :=
  ∑ j ∈ active x, if j ∈ S then window (x - embed j) else 0

theorem slope_nonneg (S : Finset Site) (x : Point 2) : 0 ≤ slope S x :=
  Finset.sum_nonneg fun _ _ => ite_nonneg (window_nonneg _) le_rfl

theorem slope_le (S : Finset Site) (x : Point 2) : slope S x ≤ ((box 5).card : ℝ) := by
  calc
    _ ≤ ∑ _j ∈ active x, (1 : ℝ) := Finset.sum_le_sum fun _ _ =>
      by split <;> first | exact window_le_one _ | exact zero_le_one
    _ = ((active x).card : ℝ) := by rw [Finset.sum_const,nsmul_eq_mul,mul_one]
    _ ≤ _ := by exact_mod_cast card_active x

theorem slope_zero {S : Finset Site} {x : Point 2} (h : Disjoint (active x) S) :
    slope S x = 0 :=
  Finset.sum_eq_zero fun _ hj => ite_eq_right (Finset.disjoint_left.mp h hj)

theorem slope_plateau {S : Finset Site} {x : Point 2} (h : nearest x ∈ S) :
    1 ≤ slope S x := by
  have h₀ (j : Site) : 0 ≤ if j ∈ S then window (x - embed j) else 0 :=
    ite_nonneg (window_nonneg _) le_rfl
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => h₀ j) (nearest_active x))
  rw [ite_eq_left h,plateau]

theorem slope_indices {V : Finset (Point 2)} {x : Point 2} (hx : x ∈ V) :
    1 ≤ slope (indices V) x :=
  slope_plateau (Finset.mem_biUnion.mpr ⟨x,hx,nearest_active x⟩)

theorem slope_far {V : Finset (Point 2)} {x : Point 2} (h : ∀ y ∈ V, 8 ≤ ‖x-y‖) :
    slope (indices V) x = 0 := by
  apply slope_zero
  refine Finset.disjoint_left.mpr fun j hj hj' => ?_
  obtain ⟨y,hy,hjy⟩ := Finset.mem_biUnion.mp hj'
  exact Finset.disjoint_left.mp (active_disjoint (h y hy)) hj hjy

theorem dose_add {S : Finset Site} (i : ↥S) (d : Rest i) (t : ℝ) (j : ↥S) :
    dose i amplitude d t j = dose i amplitude d 0 j + t := by
  by_cases h : j = i
  · rw [h,dose_at,dose_at,zero_add]
  rw [dose_other _ _ _ _ h,dose_other _ _ _ _ h,add_zero]

theorem observe_affine {S : Finset Site} (i : ↥S) (d : Rest i) (t : ℝ)
    (a : Coefficient) (x : Point 2) :
    observe (patch S (dose i amplitude d t) a) x =
      observe (patch S (dose i amplitude d 0) a) x + t * slope S x := by
  unfold observe slope
  rw [Finset.mul_sum,add_assoc,← Finset.sum_add_distrib]
  apply congrArg (fun z => 1 + z)
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j ∈ S
  · simp only [patch,dite_eq_left h,ite_eq_left h]
    rw [dose_add i d t,add_mul]
  · simp only [patch,dite_eq_right h,ite_eq_right h,mul_zero,add_zero]

theorem hasDerivAt_observe {S : Finset Site} (i : ↥S) (d : Rest i) (t : ℝ)
    (a : Coefficient) (x : Point 2) :
    HasDerivAt (fun u => observe (patch S (dose i amplitude d u) a) x) (slope S x) t := by
  rw [funext fun u => observe_affine i d u a x]
  simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (slope S x)).const_add
    (observe (patch S (dose i amplitude d 0) a) x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Minimum
end
