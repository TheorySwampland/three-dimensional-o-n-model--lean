module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave.Gradient
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Angle.Sector

/-! At one spatial point rotate every sine and cosine pair into the
value coordinate and the derivative coordinate. The transformation
is a linear involution of the full coefficient space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Normal

open MeasureTheory Set Metric Wave

abbrev Pair := Table × Table
def rows : Measure Table := Measure.addHaar
def raw : Measure Pair := rows.prod rows

instance rowsHaar : rows.IsAddHaarMeasure := by unfold rows; infer_instance
instance rawHaar : raw.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _

def rotate (x : Space) : Pair →ₗ[ℝ] Pair where
  toFun q := (fun i j => q.1 i j * Real.sin (x j) + q.2 i j * Real.cos (x j),
    fun i j => q.1 i j * Real.cos (x j) - q.2 i j * Real.sin (x j))
  map_add' q p := by ext i j <;> simp <;> ring
  map_smul' t q := by ext i j <;> simp <;> ring

theorem rotate_fst (x : Space) (q : Pair) (i j : Fin 3) :
    (rotate x q).1 i j = q.1 i j * Real.sin (x j) + q.2 i j * Real.cos (x j) := rfl

theorem rotate_snd (x : Space) (q : Pair) (i j : Fin 3) :
    (rotate x q).2 i j = q.1 i j * Real.cos (x j) - q.2 i j * Real.sin (x j) := rfl

theorem rotate_twice (x : Space) :
    (rotate x).comp (rotate x) = LinearMap.id := by
  apply LinearMap.ext
  intro q
  ext i j
  · simp only [LinearMap.comp_apply,rotate_fst,rotate_snd,LinearMap.id_apply]
    linear_combination q.1 i j * Real.sin_sq_add_cos_sq (x j)
  · simp only [LinearMap.comp_apply,rotate_fst,rotate_snd,LinearMap.id_apply]
    linear_combination q.2 i j * Real.sin_sq_add_cos_sq (x j)

theorem rotate_image (x : Space) (S : Set Pair) : raw (rotate x '' S) = raw S := by
  have he := congrArg LinearMap.det (rotate_twice x)
  rw [LinearMap.det_comp,LinearMap.det_id] at he
  have ht : |LinearMap.det (rotate x)| = 1 := by
    rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one,sq_abs,sq,sq,one_mul]
    exact he
  rw [Measure.addHaar_image_linearMap,ht,ENNReal.ofReal_one,one_mul]

theorem small_entry {A : Table} {r : ℝ} (h : A ∈ closedBall (0:Table) r) (i j : Fin 3) :
    |A i j| ≤ r := by
  rw [mem_closedBall,dist_zero_right] at h
  exact (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm (A i) j).trans
    ((norm_le_pi_norm A i).trans h))

def cube : Set Pair := closedBall (0:Table) 1 ×ˢ closedBall (0:Table) 1

theorem rotate_bound (x : Space) {q : Pair} (h : q ∈ cube) :
    rotate x q ∈ closedBall (0:Table) 2 ×ˢ closedBall (0:Table) 2 := by
  have hs (q : Table) (h : q ∈ closedBall (0:Table) 1) (i j : Fin 3) (u : ℝ) (hu : |u| ≤ 1) :
      |q i j * u| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans (small_entry h i j)
  constructor <;> rw [mem_closedBall,dist_zero_right] <;>
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr <;> intro i <;>
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr <;> intro j <;>
    rw [Real.norm_eq_abs]
  · rw [rotate_fst]
    exact (abs_add_le _ _).trans ((add_le_add (hs _ h.1 i j _ (Real.abs_sin_le_one _))
      (hs _ h.2 i j _ (Real.abs_cos_le_one _))).trans_eq (by norm_num))
  · rw [rotate_snd]
    exact (abs_sub _ _).trans ((add_le_add (hs _ h.1 i j _ (Real.abs_cos_le_one _))
      (hs _ h.2 i j _ (Real.abs_sin_le_one _))).trans_eq (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Normal
end
