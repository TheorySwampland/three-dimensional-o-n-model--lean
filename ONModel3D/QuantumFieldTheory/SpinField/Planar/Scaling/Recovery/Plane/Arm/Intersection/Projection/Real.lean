module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Predict.Variance
import Mathlib.Tactic.FieldSimp

/-! On the conditional product table, a reading from one side pairs
with the other side through its forecast on the common record. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Intersection

open MeasureTheory Finset
open Scaling.Equator.Loop.Time.Light.Wave (rest restrictBits)
open Recovery.Plane.Hole.Assembly (divide divide_rest)
open Recovery.Plane.Hole.Forecast (forecast joint table sum_table)
open Recovery.Plane.Hole.Variance (mean)
open UniqueCFT.Entropy (weight_nonneg)

local notation "Bits" => UniqueCFT.Entropy.Pattern
local notation "massOf" => UniqueCFT.Entropy.weight

variable {α : Type} [DecidableEq α] {D A X Y : Finset α}
variable (μ : ProbabilityMeasure (α → Bool))

private theorem factors (hA : A ⊆ D) {f : Bits D → ℝ}
    (hf : ∀ x y, rest A x = rest A y → f x = f y) :
    ∃ g : Bits (D \ A) → ℝ, f = g ∘ rest A := by
  refine ⟨fun a => f ((divide hA).symm (a,fun _ => false)),funext fun w => ?_⟩
  exact hf _ _ (divide_rest hA _ _).symm

private theorem marginal_fixed (hX : X ⊆ D) (hY : Y ⊆ D) (hd : Disjoint X Y)
    {f : Bits D → ℝ} (hf : ∀ x y, rest X x = rest X y → f x = f y) :
    (∑ w, Law.splitWeight μ X Y w * f w) = ∑ w, massOf μ w * f w := by
  obtain ⟨g,rfl⟩ := factors hX hf
  exact Law.marginal μ hX hY hd g

private theorem forecast_test (hA : A ⊆ D) (g : Bits D → ℝ) (u : Bits (D \ A) → ℝ) :
    (∑ w : Bits D, massOf μ w * (forecast μ hA g (rest A w) * u (rest A w))) =
      ∑ w : Bits D, massOf μ w * (g w * u (rest A w)) := by
  rw [← sum_table hA (fun w => massOf μ w * (forecast μ hA g (rest A w) * u (rest A w))),
    ← sum_table hA (fun w => massOf μ w * (g w * u (rest A w)))]
  refine sum_congr rfl fun a _ => ?_
  simp only [table,divide_rest]
  change (∑ y, joint μ hA a y * (forecast μ hA g a * u a)) =
    ∑ y, joint μ hA a y * (table hA g a y * u a)
  have hmean : (∑ y, joint μ hA a y) * forecast μ hA g a =
      ∑ y, joint μ hA a y * table hA g a y := by
    by_cases hh : Hole.Variance.mass (joint μ hA) a = 0
    · have hz (y : Bits A) : joint μ hA a y = 0 :=
        le_antisymm ((Hole.Variance.le_mass (p := joint μ hA)
          (fun _ _ => weight_nonneg μ _) a y).trans_eq hh) (weight_nonneg μ _)
      simp only [hz,sum_const_zero,zero_mul]
    · change Hole.Variance.mass (joint μ hA) a * forecast μ hA g a = _
      rw [forecast,mean]
      field_simp
  simp_rw [← mul_assoc]
  rw [← sum_mul, ← sum_mul, ← sum_mul, hmean]

private theorem forecast_rest (hA : X ∪ Y ⊆ D) (f : Bits D → ℝ)
    {S : Finset α} (hS : S ⊆ X ∪ Y) (x y : Bits D) (he : rest S x = rest S y) :
    forecast μ hA f (rest (X ∪ Y) x) = forecast μ hA f (rest (X ∪ Y) y) := by
  apply congrArg (forecast μ hA f)
  exact congrArg (restrictBits (sdiff_subset_sdiff_right D hS)) he

private theorem project_bound (hX : X ⊆ D) (hY : Y ⊆ D) (hd : Disjoint X Y)
    (f : Bits D → ℝ) (hf : ∀ x y, rest X x = rest X y → f x = f y) :
    let z (w : Bits D) := forecast μ (union_subset hX hY) f (rest (X ∪ Y) w)
    (∑ w, Law.splitWeight μ X Y w * (z w)^2) ≤ (∑ w, Law.splitWeight μ X Y w * (f w)^2) := by
  let hA := union_subset hX hY
  let z (w : Bits D) := forecast μ hA f (rest (X ∪ Y) w)
  have hz (x y : Bits D) (he : rest X x = rest X y) : z x = z y :=
    forecast_rest μ hA f subset_union_left x y he
  have hz₂ := marginal_fixed μ hX hY hd (f := fun w => (z w)^2)
    (fun x y he => congrArg (· ^ 2) (hz x y he))
  have hf₂ := marginal_fixed μ hX hY hd (f := fun w => (f w)^2)
    (fun x y he => congrArg (· ^ 2) (hf x y he))
  change (∑ w, Law.splitWeight μ X Y w * (z w)^2) ≤ (∑ w, Law.splitWeight μ X Y w * (f w)^2)
  rw [hz₂,hf₂]
  have h := Predict.variance μ hA f (fun _ => 0)
  simp only [sub_zero] at h
  exact (le_add_of_nonneg_left (sum_nonneg fun w _ => mul_nonneg (weight_nonneg μ w)
    (sq_nonneg (f w - z w)))).trans_eq h.symm

private theorem project_pair (hX : X ⊆ D) (hY : Y ⊆ D) (hd : Disjoint X Y)
    (f : Bits D → ℝ) (hf : ∀ x y, rest X x = rest X y → f x = f y)
    (g : Bits D → ℝ) (hg : ∀ x y, rest Y x = rest Y y → g x = g y) :
    let z (w : Bits D) := forecast μ (union_subset hX hY) f (rest (X ∪ Y) w)
    (∑ w, Law.splitWeight μ X Y w * (g w * f w)) =
      ∑ w, Law.splitWeight μ X Y w * (g w * z w) := by
  let hA := union_subset hX hY
  let Z := forecast μ hA f
  let z (w : Bits D) := Z (rest (X ∪ Y) w)
  obtain ⟨f₀,hf₀⟩ := factors hX hf
  obtain ⟨g₀,hg₀⟩ := factors hY hg
  have hp := Predict.resample μ hA hd g₀ f₀
  rw [← hf₀,← hg₀] at hp
  have hfapp (w : Bits D) : f₀ (rest X w) = f w := (congrFun hf₀ w).symm
  have hgapp (w : Bits D) : g₀ (rest Y w) = g w := (congrFun hg₀ w).symm
  simp only [hfapp,hgapp] at hp
  have h := marginal_fixed μ hY hX hd.symm
    (f := fun w => g w * z w)
    (fun x y he => congrArg₂ (· * ·) (hg x y he) (forecast_rest μ hA f subset_union_right x y he))
  simp only [Law.splitWeight_symm μ Y X] at h
  exact hp.trans ((forecast_test μ hA g Z).trans h.symm)

theorem split_project_real (hX : X ⊆ D) (hY : Y ⊆ D) (hd : Disjoint X Y)
    (f : Bits D → ℝ) (hf : ∀ x y, rest X x = rest X y → f x = f y) :
    ∃ z : Bits D → ℝ,
      (∀ x y, rest (X ∪ Y) x = rest (X ∪ Y) y → z x = z y) ∧
      (∑ w, Law.splitWeight μ X Y w * (z w)^2) ≤ (∑ w, Law.splitWeight μ X Y w * (f w)^2) ∧
      ∀ g : Bits D → ℝ, (∀ x y, rest Y x = rest Y y → g x = g y) →
        (∑ w, Law.splitWeight μ X Y w * (g w * f w)) =
          ∑ w, Law.splitWeight μ X Y w * (g w * z w) :=
  ⟨fun w => forecast μ (union_subset hX hY) f (rest (X ∪ Y) w),
    fun _ _ he => congrArg (forecast μ (union_subset hX hY) f) he,
    project_bound μ hX hY hd f hf, project_pair μ hX hY hd f hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Intersection
end
