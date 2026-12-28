module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Copy.Word

/-! # Conservation of mean energy, cross rows and trial columns -/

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

variable (c : Copies X D 1) (e : Copies X D n)

theorem mass (hn : 0 < n) (f : Tag → ℝ) :
    ∑ j ∈ e.labels, weight e j^2 * f (project c e j) =
      ∑ d : ↥D, f (b c d) := by
  rw [sum_labels]
  refine sum_congr rfl fun d _ => ?_
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [weight_tag,project_tag,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg n),← mul_assoc,mul_inv_cancel₀ hn',one_mul]

theorem mean_sq (hn : 0 < n) (he : Disjoint A e.labels) (m : Tag → ℝ) :
    ∑ j ∈ A ∪ e.labels, mean c e m j ^ 2 =
      (∑ j ∈ A, m j ^ 2) + ∑ d : ↥D, m (b c d) ^ 2 := by
  rw [sum_union he]
  congr 1
  · exact sum_congr rfl fun _ hj => by rw [mean_old c he m hj]
  simp only [mean,mul_pow]
  exact mass c e hn (fun j => m j ^ 2)

theorem row (hn : 0 < n) (B : Tag → Tag → ℝ) (j : Tag) :
    (∑ k ∈ e.labels, pair c e B j k ^ 2) =
      weight e j^2 * ∑ d : ↥D, B (project c e j) (b c d) ^ 2 := by
  rw [← mass c e hn (fun k => B (project c e j) k ^ 2),mul_sum]
  exact sum_congr rfl fun _ _ => by rw [pair,mul_pow,mul_pow,mul_assoc]

theorem white_sq (hn : 0 < n) (B : Tag → Tag → ℝ) :
    (∑ j ∈ e.labels, ∑ k ∈ e.labels, pair c e B j k ^ 2) =
      ∑ d : ↥D, ∑ f : ↥D, B (b c d) (b c f) ^ 2 := by
  simp only [row c e hn B]
  exact mass c e hn (fun j => ∑ f : ↥D, B j (b c f) ^ 2)

theorem cross_sq (hn : 0 < n) (he : Disjoint A e.labels) (B : Tag → Tag → ℝ) :
    (∑ j ∈ A, ∑ k ∈ e.labels, pair c e B j k ^ 2) =
      ∑ j ∈ A, ∑ d : ↥D, B j (b c d) ^ 2 := by
  exact sum_congr rfl fun j hj => by
    rw [row c e hn,weight_old he hj,project_old c he hj,one_pow,one_mul]

theorem column_eq (hn : 0 < n) (he : Disjoint L e.labels) (hA : A ⊆ L)
    (B : Tag → Tag → ℝ) {j : Tag} (hj : j ∈ L) :
    (∑ k ∈ A ∪ e.labels, pair c e B j k ^ 2) = column A c j B := by
  rw [sum_union (he.mono_left hA),column,row c e hn,weight_old he hj,project_old c he hj,
    one_pow,one_mul]
  congr 1
  exact sum_congr rfl fun _ hk => by rw [pair_old c he B hj (hA hk)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Copy
end
