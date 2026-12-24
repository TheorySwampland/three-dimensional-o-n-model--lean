module

public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Regular
public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Slice

/-! Reflection positivity across a coordinate plane at a fixed tangential
momentum. For every polynomial in the level the kernel is positive on the
plane, so the cosine coefficients of the slice form a positive Hankel matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy

open MeasureTheory Set Ward
open scoped ComplexConjugate

/-- Positivity across the plane perpendicular to the first axis. The kernel is
read at the displacement between a site and the mirror image of another. -/
def LevelPositive (K : Site → ℝ) : Prop :=
  ∀ {ι : Type} (S : Finset ι) (x : ι → Site), (∀ i ∈ S, 0 ≤ x i 0) → ∀ a : ι → ℝ,
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, a i * a j *
      K ![x i 0 + x j 0 + 1, x j 1 - x i 1, x j 2 - x i 2]

/-- The sum of level waves with the coefficients of a squared polynomial. -/
def levelWave {N : ℕ} (c : Fin N → ℝ) (k : Momentum) : ℂ :=
  ∑ i, ∑ j, ((c i * c j : ℝ) : ℂ) * wave (Pi.single 0 ((i.val + j.val + 1 : ℕ) : ℤ) : Site) k

variable {N : ℕ} (c : Fin N → ℝ)

theorem continuous_levelWave : Continuous (levelWave c) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (continuous_wave _)

theorem norm_levelWave_le (k : Momentum) : ‖levelWave c k‖ ≤ ∑ i, ∑ j, |c i * c j| := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => ?_))
  rw [norm_mul, norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem levelWave_re (k : Momentum) : (levelWave c k).re =
    ∑ i, ∑ j, c i * c j * Real.cos (((i.val + j.val : ℕ) + 1 : ℝ) * k 0) := by
  rw [levelWave, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.re_ofReal_mul, wave_single, Complex.exp_ofReal_mul_I_re]
  push_cast
  rfl

theorem level_positive {K : Site → ℝ} {G : Momentum → ℂ} (hG : Reads K G)
    (hK : LevelPositive K) : PlanePositive fun k => levelWave c k * G k := by
  intro s d
  have hv (z : Site) : (∫ k in zone, wave z k * (levelWave c k * G k)) =
      ∑ i, ∑ j, ((c i * c j : ℝ) : ℂ) * ((2 * (Real.pi : ℂ))^3 *
        K (z + Pi.single 0 ((i.val + j.val + 1 : ℕ) : ℤ))) := by
    have hi (i j : Fin N) := (integrable_wave hG.integrable
      (z + Pi.single 0 ((i.val + j.val + 1 : ℕ) : ℤ))).const_mul (((c i * c j : ℝ) : ℂ))
    have he (k : Momentum) : wave z k * (levelWave c k * G k) = ∑ i, ∑ j, ((c i * c j : ℝ) : ℂ) *
        (wave (z + Pi.single 0 ((i.val + j.val + 1 : ℕ) : ℤ)) k * G k) := by
      simp only [levelWave, Finset.mul_sum, Finset.sum_mul, wave_add]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    simp only [he]
    refine (integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j).trans
      (Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hi i j).trans
        (Finset.sum_congr rfl fun j _ => ?_))
    rw [integral_const_mul]
    exact congrArg _ (hG.value _)
  have h := complex_form (Finset.univ ×ˢ s)
    (fun z w : Fin N × (Fin 2 → ℤ) => K ![(z.1.val : ℤ) + w.1.val + 1, w.2 0 - z.2 0, w.2 1 - z.2 1])
    (fun a => (hK (Finset.univ ×ˢ s) (fun z => ![(z.1.val : ℤ), z.2 0, z.2 1])
      (fun z _ => Int.natCast_nonneg _) a).trans_eq
        (Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])) fun z => (c z.1 : ℂ) * d z.2
  let f (i : Fin N) (x : Fin 2 → ℤ) (j : Fin N) (y : Fin 2 → ℤ) : ℂ :=
    conj ((c i : ℂ) * d x) * ((c j : ℂ) * d y) *
      ((K ![(i.val : ℤ) + j.val + 1, y 0 - x 0, y 1 - x 1] : ℝ) : ℂ)
  have hf : 0 ≤ (∑ x ∈ s, ∑ y ∈ s, ∑ i, ∑ j, f i x j y).re := by
    rw [← sum_exchange]
    refine h.trans_eq (congrArg Complex.re ?_)
    simp only [Finset.sum_product]
    rfl
  have hp : 0 ≤ (2 * Real.pi)^3 := by positivity
  refine (mul_nonneg hp hf).trans_eq ?_
  rw [← Complex.re_ofReal_mul]
  refine congrArg _ ?_
  simp only [hv, Finset.mul_sum, f]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hz : (Fin.cons 0 (y - x) : Site) + Pi.single 0 ((i.val + j.val + 1 : ℕ) : ℤ) =
      ![(i.val : ℤ) + j.val + 1, y 0 - x 0, y 1 - x 1] := by
    funext a
    fin_cases a
    · simp
    · exact add_zero (y 0 - x 0)
    · exact add_zero (y 1 - x 1)
  rw [hz, map_mul, Complex.conj_ofReal]
  push_cast
  ring

theorem integrable_slice {G : Momentum → ℂ} (hm : Measurable G) {C : ℝ} (hC : ∀ k, ‖G k‖ ≤ C)
    (p : Fin 2 → ℝ) :
    IntegrableOn (fun t => (G (Fin.cons t p)).re) (Icc (-Real.pi) Real.pi) :=
  Measure.integrableOn_of_bounded (M := C) measure_Icc_lt_top.ne
    (Complex.measurable_re.comp (hm.comp (continuous_cons p).measurable)).aestronglyMeasurable
    (.of_forall fun _ => (Complex.abs_re_le_norm _).trans (hC _))

theorem level_hankel {K : Site → ℝ} {G : Momentum → ℂ} (hG : Reads K G) (hm : Measurable G)
    {C : ℝ} (hC : ∀ k, ‖G k‖ ≤ C) (hr : ∀ k, ((G k).re : ℂ) = G k)
    (hc : ∀ k ∈ interior zone \ {0}, ContinuousAt G k) (hK : LevelPositive K)
    {p : Fin 2 → ℝ} (hp : p ∈ interior (cube 2)) (h₀ : p ≠ 0) :
    HankelForm (coefficient fun t => (G (Fin.cons t p)).re) := by
  have hcons : Measurable fun t : ℝ => (Fin.cons t p : Momentum) := (continuous_cons p).measurable
  refine hankel_of_slice (integrable_slice hm hC p) fun N c => ?_
  have hae : ∀ᵐ t ∂(volume.restrict (Icc (-Real.pi) Real.pi)), t ∈ Ioo (-Real.pi) Real.pi := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hb (k : Momentum) : ‖levelWave c k * G k‖ ≤ (∑ i, ∑ j, |c i * c j|) * C := by
    rw [norm_mul]
    exact mul_le_mul (norm_levelWave_le c k) (hC k) (norm_nonneg _)
      ((norm_nonneg _).trans (norm_levelWave_le c k))
  have hmΨ : Measurable fun k => levelWave c k * G k := (continuous_levelWave c).measurable.mul hm
  refine (slice_nonneg hmΨ hb (level_positive c hG hK) hp (hae.mono fun t ht => ?_)).trans_eq ?_
  · have hk : (Fin.cons t p : Momentum) ∈ interior zone \ {0} :=
      ⟨mem_interior_cons.mpr ⟨ht, hp⟩, cons_ne_zero t h₀⟩
    exact ((continuous_levelWave c).continuousAt.mul (hc _ hk)).comp
      (f := fun q : Fin 2 → ℝ => (Fin.cons t q : Momentum)) (continuous_cons_right t).continuousAt
  · have hi : Integrable (fun t : ℝ => levelWave c (Fin.cons t p) * G (Fin.cons t p))
        (volume.restrict (Icc (-Real.pi) Real.pi)) :=
      Measure.integrableOn_of_bounded measure_Icc_lt_top.ne
        (hmΨ.comp hcons).aestronglyMeasurable (.of_forall fun t => hb _)
    refine (integral_re hi).symm.trans (integral_congr_ae (.of_forall fun t => ?_))
    change (levelWave c (Fin.cons t p) * G (Fin.cons t p)).re = _
    rw [← hr, Complex.re_mul_ofReal, levelWave_re, mul_comm]
    rfl

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy
end
