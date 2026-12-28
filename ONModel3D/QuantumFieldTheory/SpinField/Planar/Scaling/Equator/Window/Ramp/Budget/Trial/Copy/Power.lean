module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Copy

/-! # Uniform dyadic moments of the replicated likelihood and trial leg -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Copy

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable {μ : Channel.State} {X : ℝ} {D : Finset White.Tag} {A L : Finset Tag}
    {m : Tag → ℝ} {B : Tag → Tag → ℝ} {n : ℕ}

open Filter Signs

variable {j : Tag} {u v : ℝ}

theorem power_old (c : Copies X D 1) (hc : Disjoint A c.labels)
    (hw : WordBound μ (A ∪ c.labels) m B) (hB : ∀ i j, B i j = B j i)
    (r : ℕ) (hu : bulk A c (2 * price r) m B ≤ u) (ht : u ≤ 1/2) :
    ∀ᶠ n in atTop, Power r
      (fun y => polynomial μ (A ∪ (make X D A n).labels) (fun _ => 1) 1 y ^ 2) (2*u) := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨m',B',hw',hB',_,hi,_⟩ :=
    transfer c hc hw hB hn (make X D A n) (disjoint X D A n)
  have hp : 0 ≤ 2 * price r := mul_nonneg (by norm_num) (price_pos r).le
  have hi' := (hi A (Finset.Subset.refl _) _ hp).trans hu
  exact (hw'.power_old hB' r (hi'.trans ht)).mono
    (mul_le_mul_of_nonneg_left hi' (by norm_num))

theorem trial_disjoint (X : ℝ) (D : Finset White.Tag) (j : Tag) (A : Finset Tag) (n : ℕ) :
    Disjoint A (make X D (insert j A) n).labels :=
  (disjoint X D (insert j A) n).mono_left (subset_insert _ _)

theorem power_trial (c : Copies X D 1) (hc : Disjoint (insert j A) c.labels)
    (hw : WordBound μ (insert j A ∪ c.labels) m B) (hB : ∀ i j, B i j = B j i)
    (hj : j ∉ A) (i : Fin 2) (r : ℕ) (hu : bulk A c (2 * price r) m B ≤ u)
    (ht : u ≤ 1/2) (ht' : bulk A c (2 * (2 * price r)) m B ≤ 1/2)
    (hv : column A c j B ≤ v) :
    ∀ᶠ n in atTop, Power r (fun y => polynomial μ (A ∪ (make X D (insert j A) n).labels)
      (leg j i) (∫ σ, leg j i σ ∂μ.toMeasure) y ^ 2)
      (4 * m j ^ 2 * u + 8 * (2 * price r) * v) := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  let e := make X D (insert j A) n
  have he := disjoint X D (insert j A) n
  obtain ⟨m',B',hw',hB',hm,hi,hv'⟩ := transfer c hc hw hB hn e he
  rw [Finset.insert_union] at hw'
  have hA := subset_insert j A
  have hj' : j ∉ A ∪ e.labels := fun hj' =>
    (mem_union.mp hj').elim hj (disjoint_left.mp he (mem_insert_self _ _))
  have hp : 0 ≤ 2 * price r := mul_nonneg (by norm_num) (price_pos r).le
  have hi' := (hi A hA _ hp).trans hu
  have hi'' := (hi A hA _ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hp)).trans ht'
  refine (hw'.power_trial hB' hj' i r (hi'.trans ht) hi'').mono ?_
  rw [hm j (mem_insert_self _ _)]
  exact add_le_add
    (mul_le_mul_of_nonneg_left hi' (mul_nonneg (by norm_num) (sq_nonneg _)))
    (mul_le_mul_of_nonneg_left ((hv' A hA j (mem_insert_self _ _)).trans hv)
      (mul_nonneg (by norm_num) hp))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Copy
end
