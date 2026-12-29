module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Approximation

/-! The rapid core with every finite moment is closed under pointwise products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MeasureTheory

theorem four (f : regular hk) : MemLp f.val 4 q.toMeasure := by
  exact_mod_cast regular_moment f 4

theorem eight (f : regular hk) : MemLp f.val 8 q.toMeasure := by
  exact_mod_cast regular_moment f 8

theorem regular_product (f g : regular hk) : product (four f) (four g) ∈ regular hk := by
  refine ⟨rapid_of_error hk _ fun m => ?_,fun p => product_moment _ _ p
    (regular_moment f _) (regular_moment g _)⟩
  let F : rapid hk := ⟨_,f.property.1⟩
  let G : rapid hk := ⟨_,g.property.1⟩
  let price := fun x y : rapid hk => Real.sqrt (‖pack hk (2*m) x‖ *
    (2 * lpNorm x.val 4 q.toMeasure * lpNorm y.val 8 q.toMeasure ^ 2))
  refine ⟨price F G + price G F,add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),fun n => ?_⟩
  refine (mul_le_mul_of_nonneg_left (product_residual f.val g.val (four f) (four g) n)
    (zero_le_one.trans (weight_one m n))).trans ?_
  rw [mul_add]
  refine add_le_add (weighted_product F (four f) _ (four g) (eight g) _ _) ?_
  let S := cubes.box n
  have hv : MemLp ((source hk).localize S f.val) 8 q.toMeasure := by
    exact_mod_cast local_moment hk S f.val 8
  refine (weighted_product G (four g) _ (local_four hk S f.val) hv _ _).trans ?_
  have hz : lpNorm ((source hk).localize S f.val) 8 q.toMeasure ≤ lpNorm f.val 8 q.toMeasure := by
    simpa using local_lp hk S 8 (by decide) (regular_moment f 8)
  unfold price
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg hz 2)
      (mul_nonneg (by norm_num) lpNorm_nonneg)) (norm_nonneg _))

def times (f g : regular hk) : regular hk := ⟨_,regular_product f g⟩

theorem times_ae (f g : regular hk) :
    ⇑(times f g).val =ᵐ[q.toMeasure] ⇑f.val * ⇑g.val := product_ae (four f) (four g)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
