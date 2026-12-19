module

public import QFTModel.ONModel3D.Definition

/-! The one-component model has exactly the Ising spins,
their single-site probabilities and their interaction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.Ising

open MeasureTheory
open scoped InnerProductSpace Pointwise

/-- The one-component inner product is multiplication. -/
theorem inner_eq_mul (x y : Spin 1) : ⟪x.val, y.val⟫_ℝ = x.val 0 * y.val 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  change (∑ i : Fin 1, y.val i * star (x.val i)) = _
  rw [Fin.sum_univ_one, star_trivial, mul_comm]
  rfl

/-- The only possible values of the coordinate are the two signs. -/
theorem coordinate (x : Spin 1) : x.val 0 = 1 ∨ x.val 0 = -1 := by
  have hx : ‖x.val‖ = 1 := by simp
  have he := inner_eq_mul x x
  rw [real_inner_self_eq_norm_sq, hx, one_pow, ← pow_two] at he
  exact sq_eq_one_iff.mp he.symm

/-- Identify the two Ising signs with the unit sphere in one dimension. -/
def spinEquiv : Bool ≃ Spin 1 where
  toFun b := ⟨EuclideanSpace.single 0 (if b then 1 else -1 : ℝ), by
    apply Metric.mem_sphere.mpr
    rw [dist_zero_right, EuclideanSpace.single, PiLp.norm_single]
    cases b <;> simp⟩
  invFun x := decide (x.val 0 = 1)
  left_inv b := by cases b <;> norm_num [EuclideanSpace.single]
  right_inv x := by
    apply Subtype.ext
    ext i
    have hi : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    rcases coordinate x with hx | hx <;> rw [hi] <;> norm_num [EuclideanSpace.single, hx]

/-- The Boolean convention uses true for the positive spin. -/
theorem spinEquiv_apply (b : Bool) : (spinEquiv b).val 0 = if b then 1 else -1 := by
  exact PiLp.single_eq_same (β := fun _ : Fin 1 => ℝ) 2 (0 : Fin 1) (if b then (1 : ℝ) else -1)

/-- Each Ising spin has mass one half under the normalized surface measure. -/
theorem mass (b : Bool) : (sphereLaw 1).real {spinEquiv b} = 1 / 2 := by
  let x := spinEquiv b
  let y := spinEquiv (!b)
  have hop : y.val = -x.val := by
    ext i
    have hi : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    rw [hi]
    change (spinEquiv (!b)).val 0 = -(spinEquiv b).val 0
    cases b <;> simp [spinEquiv_apply]
  have hxy : x ≠ y := spinEquiv.injective.ne (by cases b <;> decide)
  have hu : ({x} : Set (Spin 1)) ∪ {y} = Set.univ := by
    ext z
    obtain ⟨c, rfl⟩ := spinEquiv.surjective z
    cases b <;> cases c <;> simp [x, y]
  have hsum : (sphereLaw 1).real {x} + (sphereLaw 1).real {y} = 1 := by
    rw [← measureReal_union (Set.disjoint_singleton.mpr hxy) (measurableSet_singleton y), hu]
    simp
  have hsame : sphereLaw 1 {y} = sphereLaw 1 {x} := by
    let μ := (volume : Measure (SpinSpace 1))
    have hneg : ∀ s : Set (SpinSpace 1), μ (-s) = μ s := fun s =>
      (LinearIsometryEquiv.neg ℝ (E := SpinSpace 1)).measurePreserving.measure_preimage_emb
        (MeasurableEquiv.neg (SpinSpace 1)).measurableEmbedding s
    have hh : Set.Ioo (0 : ℝ) 1 • ({y.val} : Set (SpinSpace 1)) =
        -(Set.Ioo (0 : ℝ) 1 • ({x.val} : Set (SpinSpace 1))) := by
      rw [hop, Set.smul_singleton, Set.smul_singleton]
      ext z
      simp only [Set.mem_neg, Set.mem_image, smul_neg, neg_eq_iff_eq_neg]
    rw [sphereLaw, smul_apply, smul_apply, μ.toSphere_apply' (measurableSet_singleton y),
      μ.toSphere_apply' (measurableSet_singleton x), Set.image_singleton, Set.image_singleton,
      hh, hneg]
  have he : (sphereLaw 1).real {y} = (sphereLaw 1).real {x} := congrArg ENNReal.toReal hsame
  rw [he, ← two_mul] at hsum
  exact (eq_div_iff (two_ne_zero : (2 : ℝ) ≠ 0)).mpr ((mul_comm _ _).trans hsum)

end QFTModel.ONModel3D.Ising
end
