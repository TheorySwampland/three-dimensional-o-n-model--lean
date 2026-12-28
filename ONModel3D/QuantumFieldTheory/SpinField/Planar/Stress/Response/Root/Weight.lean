module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Flux
import UniqueCFT.Analysis.HarmonicProfile

/-! Siting the rooted table in physical space. Only position derivatives
change units. The homogeneous strain term then uses exactly the affine
weights from the original measurement plan. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology


variable {I : Type} {T : Grid.Table I} {h M C : ℝ} {n : ℕ} {i : Fin n → I}
    {e o : Point 2}

/-- Physical positions of a table rooted at displacement e from the
center o of its cell. -/
def points (T : Grid.Table I) (h : ℝ) (o e : Point 2) (n : ℕ) (i : Fin n → I) :
    Fin n → Point 2 := fun j => h • T.pos (i j) + (o + e)

def affine (A : Tensor) (T : Grid.Table I) : Weight I :=
  fun n i b => Chain.weight n A (T.pos ∘ i) b

def exactWeight (ψ : RealTest) (T : Grid.Table I) (h : ℝ) (o e : Point 2) : Weight I :=
  fun n i b => h⁻¹ ^ Chain.steps b * Flux.coefficient ψ n (points T h o e n i) b

def correction (v : Point 2 → Point 2) (T : Grid.Table I) (h : ℝ)
    (o e : Point 2) : Weight I :=
  fun n i b => h⁻¹ ^ Chain.steps b * Flux.term v n (points T h o e n i) b

theorem pos_bound (ht : T.pos T.root = 0) (hi : Grid.Included T M n i) :
    ∀ j, ‖(T.pos ∘ i) j‖ ≤ M := by
  obtain ⟨⟨hn, h⟩, _, hd⟩ := hi
  intro j
  have hj := hd j ⟨0,hn⟩
  rw [h, ht, sub_zero] at hj
  exact (UniqueCFT.norm_le_euclidean_radius _).trans hj

theorem bounded_affine (ht : T.pos T.root = 0) (hM : 1 ≤ M) {A : Tensor}
    (hC : 0 ≤ C) (ha : ∀ j k, |A j k| ≤ C) : Bounded T M (180 * C) (affine A T) :=
  fun _ _ _ hi b => Chain.weight_bound_of_entry _ hM hC ha (pos_bound ht hi) b

theorem points_bound (ht : T.pos T.root = 0) (hh : 0 < h) (hM : 1 ≤ M)
    (he : ‖e‖ ≤ h) (o : Point 2) (hi : Grid.Included T M n i) :
    ∀ j, ‖points T h o e n i j - o‖ ≤ 2 * (h * M) := by
  intro j
  rw [points, add_sub_assoc, show o + e - o = e by abel, two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_
    (he.trans (le_mul_of_one_le_right hh.le hM)))
  rw [norm_smul, Real.norm_of_nonneg hh.le]
  exact mul_le_mul_of_nonneg_left (pos_bound ht hi j) hh.le

theorem affine_conversion (T : Grid.Table I) (hh : 0 < h) (A : Tensor)
    (o e : Point 2) (i : Fin n → I) (b : Fin n → Posterior.Axis) :
    h⁻¹ ^ Chain.steps b * Chain.weight n A (points T h o e n i) b = affine A T n i b := by
  unfold points
  rw [Chain.weight_translate n A (fun j => h • T.pos (i j)) b (o + e)]
  erw [dilate_weight n A h (T.pos ∘ i) b, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ hh.ne')]
  rfl

theorem split (ψ : RealTest) (ht : T.pos T.root = 0) (hh : 0 < h) (hM : 1 ≤ M)
    (he : ‖e‖ ≤ h) (hs : 2 * (h*M) ≤ 1/4) (o : Point 2) (hi : Grid.Included T M n i)
    (b : Fin n → Posterior.Axis) :
    exactWeight ψ T h o e n i b = affine (Stress.strain (velocity ψ) o) T n i b +
      correction (Flux.quadratic (Flux.field (velocity ψ)) o) T h o e n i b +
      correction (Flux.remainder (Flux.field (velocity ψ)) o) T h o e n i b := by
  rw [exactWeight, Flux.coefficient_split ψ o (Flux.close hs (points_bound ht hh hM he o hi)),
    mul_add, mul_add, affine_conversion _ hh]
  rfl

theorem correction_bound {k : ℕ} {v : Point 2 → Point 2} (ht : T.pos T.root = 0)
    (hh : 0 < h) (hM : 1 ≤ M) (he : ‖e‖ ≤ h) (hC : 0 ≤ C)
    (hv : Chain.LocalBound (Flux.rigid v) (Flux.triangle v) o (2*(h*M)) C k) :
    Bounded T M (50000 * C * 2 ^ (k+3) * (h*M)^k) (correction v T h o e) := by
  intro n hn i hi b
  have hb : Chain.steps b ≤ 3 := by
    exact (Finset.card_filter_le Finset.univ _).trans (by simpa using hn)
  rw [correction, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hh) _)]
  refine (mul_le_mul_of_nonneg_left
    (hv.coefficient hC (by positivity) n (points_bound ht hh hM he o hi) b)
    (by positivity)).trans ?_
  calc
    _ = 50000 * C * 2 ^ (k + Chain.steps b) * (h*M)^k * M ^ Chain.steps b := by
      rw [pow_add, pow_add, mul_pow 2 (h*M) k, mul_pow 2 (h*M), mul_pow h M (Chain.steps b),
        inv_pow]
      field_simp
    _ ≤ _ := by
      gcongr
      linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
