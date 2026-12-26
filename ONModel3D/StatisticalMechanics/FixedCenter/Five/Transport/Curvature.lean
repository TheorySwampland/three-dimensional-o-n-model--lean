module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Segment

/-! A jointly measurable expression for the squared Hessian along the transport
segment. The choice of gradient extension can vary with the interpolation parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport

open Matrix MeasureTheory Set Linear

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ → ℝ} {s : ℝ}
  {a d : ι → ℝ} {g : (ι → ℝ) → ι → ℝ} {p q : (ι → ℝ) → ℝ}
  {μ ν : Measure (ι → ℝ)} {π : Measure ((ι → ℝ) × (ι → ℝ))}
local notation "E" => (ι → ℝ)
local notation "P" => ((ι → ℝ) × (ι → ℝ))

/-- The integrand for a fixed contact pair. -/
def curvature (c : ℝ → ℝ) (π : Measure P) (z : P) (s : ℝ) : ℝ :=
  hsSq (hessian (weight c z) (jac (target π) z.1) s)

/-- Expected squared Hessian at an interpolated position. -/
def energy (c : ℝ → ℝ) (π : Measure P) (s : ℝ) : ℝ := ∫ z, curvature c π z s ∂π

theorem curvature_nonneg (c : ℝ → ℝ) (π : Measure P) (z : P) (s : ℝ) :
    0 ≤ curvature c π z s := hsSq_nonneg _

theorem energy_nonneg (c : ℝ → ℝ) (π : Measure P) (s : ℝ) : 0 ≤ energy c π s :=
  integral_nonneg fun z => curvature_nonneg c π z s

theorem measurable_matrix_inv :
    Measurable (fun M : Matrix ι ι ℝ => M⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable

omit [DecidableEq ι] in
private theorem measurable_mul {A B : P × ℝ → Matrix ι ι ℝ}
    (ha : Measurable A) (hb : Measurable B) :
    Measurable (fun x => A x * B x) := by
  refine Matrix.measurable_iff.mpr fun i j => ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ fun _ _ => ha.eval_matrix.mul hb.eval_matrix

theorem measurable_curvature (hc : Smooth c) (π : Measure P) :
    Measurable (Function.uncurry (curvature c π)) := by
  have hL : Measurable (fun z : P × ℝ => jac (target π) z.1.1) :=
    (measurable_jac _).comp (measurable_fst.comp measurable_fst)
  have hA : Measurable (fun z : P × ℝ => diagonal (weight c z.1)) :=
    (hc.continuous_weight.matrix_diagonal.comp continuous_fst).measurable
  have hB : Measurable (fun z : P × ℝ => 1 - jac (target π) z.1.1) := by
    refine Matrix.measurable_iff.mpr fun i j => ?_
    exact measurable_const.sub (hL.eval_matrix (i := i) (j := j))
  have hM : Measurable (fun z : P × ℝ => mix (jac (target π) z.1.1) z.2) := by
    refine Matrix.measurable_iff.mpr fun i j => ?_
    simp only [mix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((measurable_const.sub measurable_snd).mul measurable_const).add
      (measurable_snd.mul (hL.eval_matrix (i := i) (j := j)))
  exact continuous_hsSq.measurable.comp
    (measurable_mul (measurable_mul hA hB) (measurable_matrix_inv.comp hM))

theorem ExtendsSpeed.integral_hsSq_eq [IsProbabilityMeasure μ] (h : ExtendsSpeed π c s g)
    (hp : HasDensity (Icc a d) p μ) (hq : HasDensity (Icc a d) q ν)
    (hc : Smooth c) (hs : s ∈ Icc 0 1) (hπ : IsPlan μ ν π) (hr : Regular (Icc a d) c π) :
    (∫ z, hsSq (jac g (point s z)) ∂π) = energy c π s := by
  apply integral_congr_ae
  filter_upwards [h.ae_jac hp hq hc hs hπ hr] with z hz
  exact congrArg hsSq hz.2

theorem integrable_hsSq_jac [IsFiniteMeasure μ] (h : ∃ L, LipschitzWith L g) :
    Integrable (fun w => hsSq (jac g w)) μ := by
  obtain ⟨L, hL⟩ := h
  unfold hsSq
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  have hm := (measurable_jac g).eval_matrix (i := i) (j := j)
  let C := (L : ℝ) * ‖(Pi.single j 1 : E)‖
  refine (integrable_const (μ := μ) (C ^ 2)).mono' (hm.pow_const 2).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x => ?_
  rw [norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_le_pi_norm _ i).trans (((fderiv ℝ g x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hL) (norm_nonneg _)))

theorem ExtendsSpeed.hsSq_map [IsProbabilityMeasure μ] (h : ExtendsSpeed π c s g)
    (hp : HasDensity (Icc a d) p μ) (hq : HasDensity (Icc a d) q ν)
    (hc : Smooth c) (hs : s ∈ Icc 0 1) (hπ : IsPlan μ ν π) (hr : Regular (Icc a d) c π) :
    (∫ w, hsSq (jac g w) ∂π.map (point s)) = energy c π s := by
  have hm : Measurable (fun w => hsSq (jac g w)) :=
    continuous_hsSq.measurable.comp (measurable_jac g)
  rw [integral_map (continuous_point s).measurable.aemeasurable hm.aestronglyMeasurable]
  exact h.integral_hsSq_eq hp hq hc hs hπ hr

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport
