module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Action
import Mathlib.Tactic.Ring

/-! Covariances of the coordinates which see the field are bounded by the
covariance along the empty axis, research/critical-state/work/moderate.md, section 1,
item 1. The weights at every site may point in any direction orthogonal to the
empty axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare

open LeeYang MeasureTheory

variable {I : Type} [Fintype I] {N : ℕ+} {b : Fin N} {H : (I → Spin N) → ℝ}

/-- The direction with weight `f` on the empty axis and weights `w` on the others. -/
def ray (b : Fin N) (f : I → ℝ) (w : I → Fin N → ℝ) : Axis I N → ℝ
  | none => 0
  | some (i, j) => if j = b then f i else w i j

omit [Fintype I] in
theorem causal_ray {f : I → ℝ} {w : I → Fin N → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hw : ∀ i, ∑ j ∈ Finset.univ.erase b, w i j ^ 2 ≤ f i ^ 2) : ray b f w ∈ causal I b := by
  refine ⟨rfl, fun i => ?_⟩
  simp only [ray, ite_true]
  refine ⟨hf i, (Finset.sum_congr rfl fun j hj => ?_).trans_le (hw i)⟩
  rw [ite_eq_right (Finset.mem_erase.mp hj).1]

theorem signal_ray (f : I → ℝ) (w : I → Fin N → ℝ) (σ : I → Spin N) :
    signal b (ray b f w) σ =
      (linearField b w σ : ℂ) - Complex.I * (projection f b σ : ℂ) := by
  have h (i : I) : LeeYang.source b i (ray b f w) (σ i).val =
      ((∑ j ∈ Finset.univ.erase b, w i j * (σ i).val j : ℝ) : ℂ) -
        Complex.I * ((f i * (σ i).val b : ℝ) : ℂ) := by
    change ∑ j, phase b j * (ray b f w (some (i, j)) : ℂ) * ((σ i).val j : ℂ) = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), add_comm, Complex.ofReal_sum,
      sub_eq_add_neg]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj => ?_) ?_
    · have hj := (Finset.mem_erase.mp hj).1
      simp [phase, ray, hj]
    · simp only [phase, ray, ite_true]
      push_cast
      ring
  rw [signal, Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib, linearField, projection]
  push_cast
  rw [Finset.mul_sum]

theorem continuous_linear (w : I → Fin N → ℝ) : Continuous (linearField b w) :=
  continuous_linearField _ _

/-- Item 1 for arbitrary directions at the sites. -/
theorem covariance_linear_le (h : Admits b H) {f g : I → ℝ} {w y : I → Fin N → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hw : ∀ i, ∑ j ∈ Finset.univ.erase b, w i j ^ 2 ≤ f i ^ 2)
    (hy : ∀ i, ∑ j ∈ Finset.univ.erase b, y i j ^ 2 ≤ g i ^ 2) :
    |covariance H (linearField b w) (linearField b y)| ≤
      covariance H (projection f b) (projection g b) := by
  have hc (w' : I → Fin N → ℝ) (hw' : ∀ i, ∑ j ∈ Finset.univ.erase b, w' i j ^ 2 ≤ f i ^ 2) :
      covariance H (linearField b w') (linearField b y) ≤
        covariance H (projection f b) (projection g b) :=
    h.compare (causal_ray hf hw') (causal_ray hg hy) (continuous_linear _)
      (continuous_projection _ _) (continuous_linear _) (continuous_projection _ _)
      (signal_ray f w') (signal_ray g y)
  have hn := hc (fun i j => -w i j) (by simpa only [neg_sq] using hw)
  have he : linearField b (fun i j => -w i j) = fun σ : I → Spin N => -linearField b w σ := by
    funext σ
    simp only [linearField, neg_mul, Finset.sum_neg_distrib]
  rw [he, covariance_neg_left] at hn
  exact abs_le'.mpr ⟨hc w hw, hn⟩

/-- The sum of `f` times the coordinate in the direction `e`. -/
theorem linearField_direction (f : I → ℝ) (e : Fin N → ℝ) (σ : I → Spin N) :
    linearField b (fun i j => f i * e j) σ =
      ∑ j ∈ Finset.univ.erase b, e j * projection f j σ := by
  simp only [linearField, projection, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem covariance_direction_le (h : Admits b H) {f g : I → ℝ} {d e : Fin N → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hd : ∑ j ∈ Finset.univ.erase b, d j ^ 2 ≤ 1) (he : ∑ j ∈ Finset.univ.erase b, e j ^ 2 ≤ 1) :
    |covariance H (fun σ => ∑ j ∈ Finset.univ.erase b, d j * projection f j σ)
        (fun σ => ∑ j ∈ Finset.univ.erase b, e j * projection g j σ)| ≤
      covariance H (projection f b) (projection g b) := by
  have hs (f : I → ℝ) {e : Fin N → ℝ} (he : ∑ j ∈ Finset.univ.erase b, e j ^ 2 ≤ 1) (i : I) :
      ∑ j ∈ Finset.univ.erase b, (f i * e j) ^ 2 ≤ f i ^ 2 := by
    simp only [mul_pow, ← Finset.mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg _) he
  simpa only [funext (linearField_direction _ _)] using
    covariance_linear_le h hf hg (hs f hd) (hs g he)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare
end
