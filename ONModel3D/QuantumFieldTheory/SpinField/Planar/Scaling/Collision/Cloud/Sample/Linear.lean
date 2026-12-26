module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Sample.Basic

/-! Independent finite samples can be rearranged before any sign
conditions on their weights are imposed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

variable {I J : Type}

theorem sample_add (L : List (I →₀ ℝ)) (f g : List I → ℝ) :
    sample L (fun p => f p + g p) = sample L f + sample L g := by
  induction L generalizing f g with
  | nil => rfl
  | cons w L ih =>
    simp only [sample, sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [ih (fun p => f (i :: p)) (fun p => g (i :: p)), mul_add]

theorem sample_sub (L : List (I →₀ ℝ)) (f g : List I → ℝ) :
    sample L (fun p => f p - g p) = sample L f - sample L g := by
  induction L generalizing f g with
  | nil => rfl
  | cons w L ih =>
    simp only [sample, sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [ih (fun p => f (i :: p)) (fun p => g (i :: p)), mul_sub]

theorem sample_sum (L : List (I →₀ ℝ)) (s : Finset J) (F : J → List I → ℝ) :
    sample L (fun p => ∑ j ∈ s, F j p) = ∑ j ∈ s, sample L (F j) := by
  induction L generalizing F with
  | nil => rfl
  | cons w L ih =>
    simp only [sample, sum]
    rw [Finset.sum_comm (s := s)]
    exact Finset.sum_congr rfl fun i _ => by
      rw [ih (fun j p => F j (i :: p)), Finset.mul_sum]

theorem sample_comm (L : List (I →₀ ℝ)) (M : List (J →₀ ℝ)) (f : List I → List J → ℝ) :
    sample L (fun p => sample M (f p)) = sample M (fun q => sample L (fun p => f p q)) := by
  induction L generalizing f with
  | nil => rfl
  | cons w L ih =>
    simp only [sample, sum]
    rw [sample_sum M w.support (fun i q => w i * sample L (fun p => f (i :: p) q))]
    exact Finset.sum_congr rfl fun i _ => by
      rw [sample_const_mul, ih (fun p => f (i :: p))]

theorem sample_append (L M : List (I →₀ ℝ)) (f : List I → ℝ) :
    sample (L ++ M) f = sample L (fun p => sample M (fun q => f (p ++ q))) := by
  induction L generalizing f with
  | nil => rfl
  | cons w L ih =>
    simp only [List.cons_append, sample, sum]
    exact Finset.sum_congr rfl fun i _ => by rw [ih (fun p => f (i :: p))]

theorem sample_perm {L M : List (I →₀ ℝ)} {f : List I → ℝ} (h : L.Perm M)
    (hf : ∀ {p q}, List.Perm p q → f p = f q) : sample L f = sample M f := by
  induction h generalizing f with
  | nil => rfl
  | cons w _ ih =>
    simp only [sample, sum]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (w i * ·) (ih (f := fun p => f (i :: p)) fun h => hf (.cons i h))
  | swap w u L =>
    simp only [sample, sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm]
    exact congrArg (fun c => w i * (u j * c)) (sample_congr fun p _ => hf (.swap i j p))
  | trans _ _ h₁ h₂ => exact (h₁ hf).trans (h₂ hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
