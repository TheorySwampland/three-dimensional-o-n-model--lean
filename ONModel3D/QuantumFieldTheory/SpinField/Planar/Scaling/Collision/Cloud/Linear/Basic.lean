module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear

/-! Integration against a finite signed vector is linear in both
arguments. Composition with a family of vectors and drawing a whole
word commute with evaluation, even if some coefficients cancel. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

variable {I J : Type}

theorem sum_zero (f : I → ℝ) : sum 0 f = 0 := by simp [sum]

theorem sum_add (w v : I →₀ ℝ) (f : I → ℝ) : sum (w + v) f = sum w f + sum v f :=
  Finsupp.sum_add_index' (f := w) (g := v) (h := fun i c => c * f i)
    (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem sum_smul (c : ℝ) (w : I →₀ ℝ) (f : I → ℝ) : sum (c • w) f = c * sum w f := by
  refine (Finsupp.sum_smul_index (b := c) (g := w) (h := fun i x => x * f i)
    (fun _ => zero_mul _)).trans ?_
  simp only [Finsupp.sum, sum, Finset.mul_sum, mul_assoc]

theorem sum_neg (w : I →₀ ℝ) (f : I → ℝ) : sum (-w) f = -sum w f := by
  simpa only [neg_one_smul, neg_one_mul] using sum_smul (-1) w f

theorem sum_sub (w v : I →₀ ℝ) (f : I → ℝ) : sum (w - v) f = sum w f - sum v f := by
  rw [sub_eq_add_neg, sum_add, sum_neg, sub_eq_add_neg]

theorem sum_const_mul (w : I →₀ ℝ) (c : ℝ) (f : I → ℝ) :
    sum w (fun i => c * f i) = c * sum w f := by
  simp only [sum, Finset.mul_sum, mul_left_comm _ c]

theorem sum_mul (w : I →₀ ℝ) (f : I → ℝ) (c : ℝ) :
    sum w (fun i => f i * c) = sum w f * c := by
  simp only [sum, Finset.sum_mul, mul_assoc]

theorem sum_add_fun (w : I →₀ ℝ) (f g : I → ℝ) :
    sum w (fun i => f i + g i) = sum w f + sum w g := by
  simp only [sum, mul_add, Finset.sum_add_distrib]

theorem sum_sub_fun (w : I →₀ ℝ) (f g : I → ℝ) :
    sum w (fun i => f i - g i) = sum w f - sum w g := by
  simp only [sum, mul_sub, Finset.sum_sub_distrib]

theorem sum_finsetSum (w : I →₀ ℝ) (s : Finset J) (F : J → I → ℝ) :
    sum w (fun i => ∑ j ∈ s, F j i) = ∑ j ∈ s, sum w (F j) := by
  simp only [sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem sum_comm (w : I →₀ ℝ) (v : J →₀ ℝ) (F : I → J → ℝ) :
    sum w (fun i => sum v (F i)) = sum v (fun j => sum w (fun i => F i j)) := by
  simp only [sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem sum_pure (i : I) (f : I → ℝ) : sum (Cloud.pure i) f = f i := by
  rw [sum, Cloud.pure, Finsupp.support_single i one_ne_zero, Finset.sum_singleton,
    Finsupp.single_eq_same, one_mul]

theorem sum_act (φ : I → J →₀ ℝ) (w : I →₀ ℝ) (f : J → ℝ) :
    sum (act φ w) f = sum w (fun i => sum (φ i) f) := by
  refine (Finsupp.sum_finsetSum_index (s := w.support) (g := fun i => w i • φ i)
    (h := fun j c => c * f j) (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)).symm.trans ?_
  exact Finset.sum_congr rfl fun i _ => sum_smul (w i) (φ i) f

theorem sum_draw (L : List (I →₀ ℝ)) (f : List I → ℝ) : sum (draw L) f = sample L f := by
  induction L generalizing f with
  | nil => exact sum_pure [] f
  | cons w L ih =>
    simp only [draw, sample, sum_act, sum_pure, ih]

theorem mem_pure {i j : I} : j ∈ (Cloud.pure i).support ↔ j = i := by
  rw [Cloud.pure, Finsupp.support_single i one_ne_zero, Finset.mem_singleton]

theorem mem_act {φ : I → J →₀ ℝ} {w : I →₀ ℝ} {j : J} (hj : j ∈ (act φ w).support) :
    ∃ i ∈ w.support, j ∈ (φ i).support := by
  rw [Finsupp.mem_support_iff, act, Finsupp.finsetSum_apply] at hj
  obtain ⟨i, hi, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  exact ⟨i, hi, Finsupp.support_smul (Finsupp.mem_support_iff.mpr he)⟩

theorem mem_draw {L : List (I →₀ ℝ)} {p : List I} (hp : p ∈ (draw L).support) : Picks L p := by
  induction L generalizing p with
  | nil =>
    rw [draw, mem_pure] at hp
    exact hp.symm ▸ Picks.nil
  | cons w L ih =>
    rw [draw] at hp
    obtain ⟨i, hi, hp⟩ := mem_act hp
    obtain ⟨q, hq, hp⟩ := mem_act hp
    exact (mem_pure.mp hp).symm ▸ Picks.cons hi (ih hq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
