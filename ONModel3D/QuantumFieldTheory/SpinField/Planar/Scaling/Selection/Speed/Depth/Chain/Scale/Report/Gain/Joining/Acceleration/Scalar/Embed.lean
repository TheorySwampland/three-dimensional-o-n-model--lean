module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Coordinate

/-! The image of the real slice is isometric. Evaluation on
the two separate coordinates determines the entire vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar

open Filter
open scoped Topology

open Complex
open scoped ComplexConjugate

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Use the scalar actions of the normed space for operator norms. -/
instance (priority := high) realModule : Module ℝ (Hull E) :=
  (inferInstance : NormedSpace ℝ (Hull E)).toModule

instance (priority := high) complexModule : Module ℂ (Hull E) :=
  (inferInstance : NormedSpace ℂ (Hull E)).toModule

instance (priority := high) realAction : SMul ℝ (Hull E) :=
  (inferInstance : NormedSpace ℝ (Hull E)).toSMul

instance (priority := high) complexAction : SMul ℂ (Hull E) :=
  (inferInstance : NormedSpace ℂ (Hull E)).toSMul

theorem ext {z w : Hull E} (h : ∀ f : Test E, z.val f = w.val f) : z = w :=
  Subtype.ext (ContinuousLinearMap.ext h)

theorem re_pair (x y : E) : real E (pair x y) = x :=
  dual_ext fun f => by simp [read_real,pair_apply]

theorem im_pair (x y : E) : imag E (pair x y) = y :=
  dual_ext fun f => by simp [read_imag,pair_apply]

theorem pair_zero (x : E) (f : Test E) : (pair x 0).val f = (f x:ℂ) := by
  simp [pair_apply]

theorem pair_norm (x : E) : ‖pair x 0‖ ≤ ‖x‖ := by
  apply (pair x 0).val.opNorm_le_bound (norm_nonneg _)
  intro f
  rw [pair_zero,Complex.norm_real,mul_comm]
  exact f.le_opNorm _

def embed (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : E →L[ℝ] Hull E :=
  LinearMap.mkContinuous
    { toFun := fun x => pair x 0
      map_add' := fun x y => ext fun f => by
        change (pair (x+y) 0).val f = (pair x 0).val f + (pair y 0).val f
        simp only [pair_zero,map_add,ofReal_add]
      map_smul' := fun c x => ext fun f => by
        change (pair (c • x) 0).val f = c • (pair x 0).val f
        simp only [pair_zero,map_smul,real_smul,smul_eq_mul,ofReal_mul] }
    1 (fun x => by rw [one_mul]; exact pair_norm _)

theorem embed_apply (x : E) (f : Test E) : (embed E x).val f = (f x:ℂ) := pair_zero x f

theorem real_embed (x : E) : real E (embed E x) = x := re_pair x 0

theorem imag_embed (x : E) : imag E (embed E x) = 0 := im_pair x 0

theorem embed_norm (x : E) : ‖embed E x‖ = ‖x‖ :=
  le_antisymm (pair_norm x) ((congrArg norm (real_embed x).symm).trans_le (first_norm _))

theorem real_norm (z : Hull E) : ‖real E z‖ ≤ ‖z‖ := first_norm z

theorem imag_norm (z : Hull E) : ‖imag E z‖ ≤ ‖z‖ := second_norm z

theorem parts (x y : E) : embed E x + I • embed E y = pair x y := by
  refine ext fun f => ?_
  change (embed E x).val f + I * (embed E y).val f = _
  rw [embed_apply,embed_apply,pair_apply]

theorem decompose (z : Hull E) : embed E (real E z) + I • embed E (imag E z) = z :=
  (parts _ _).trans (restore z)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar
end
