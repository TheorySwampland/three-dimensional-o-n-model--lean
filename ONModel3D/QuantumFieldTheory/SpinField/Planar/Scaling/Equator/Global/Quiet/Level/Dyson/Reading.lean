module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Dyson.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Dyson.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Word.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Tilt.Real

/-! The exponential of the accumulated trace, multiplied by an
arbitrary word of readings. Work in real square space before projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Dyson

open Critical MeasureTheory Real

variable {Q : FieldLaw 2} (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)

/-- The path of rotated readings in real square space. -/
def rotated (x : Lp ℝ 2 Q.toMeasure) (s : ℝ) : Lp ℝ 2 Q.toMeasure :=
  Lp.compMeasurePreserving _ (ht s) x

theorem rotated_continuous (x : Lp ℝ 2 Q.toMeasure) : Continuous (rotated ht x) :=
  tilt_real_continuous ht x

theorem rotated_ae {x : Lp ℝ 2 Q.toMeasure} {X : Field 2 → ℝ}
    (hx : ⇑x =ᵐ[Q.toMeasure] X) (s : ℝ) :
    ⇑(rotated ht x s) =ᵐ[Q.toMeasure] X ∘ tiltField s :=
  (Lp.coeFn_compMeasurePreserving x (ht s)).trans ((ht s).quasiMeasurePreserving.ae_eq_comp hx)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {j : Recovery.Plane.space Q →ₗᵢ[ℂ] H} {c : ℝ}
    {X : Field 2 → ℝ} (h : TraceAction M j c X)

def reading (h : TraceAction M j c X) : Lp ℝ 2 Q.toMeasure :=
  (MemLp.of_bound h.measurable.aestronglyMeasurable c
    (.of_forall fun w => (Real.norm_eq_abs _).trans_le (h.bound w))).toLp X

theorem reading_ae : ⇑(reading h) =ᵐ[Q.toMeasure] X := MemLp.coeFn_toLp _

theorem rotated_bound (s : ℝ) : ∀ᵐ w ∂Q.toMeasure, |rotated ht (reading h) s w| ≤ c := by
  filter_upwards [rotated_ae ht (reading_ae h) s] with w hw
  rw [hw]
  exact h.bound _

theorem accumulated_bound (r : ℝ) :
    ∀ᵐ w ∂Q.toMeasure, |primitive (rotated ht (reading h)) r w| ≤ |r| * c := by
  simpa only [primitive,sub_zero] using
    integral_ae_bound (rotated_continuous ht _) (rotated_bound ht h) 0 r

def factor (X : Field 2 → ℝ) (l : Word) := angleProduct (fun _ : Unit => X) l

include h in
theorem factor_bound (l : Word) (w : Field 2) : |factor X l w| ≤ price c l := by
  induction l with
  | nil => exact abs_one.le
  | cons p l ih =>
    change |X (tiltField p.1 w) * factor X l w| ≤ c * price c l
    rw [abs_mul]
    exact mul_le_mul (h.bound _) ih (abs_nonneg _) h.nonneg

theorem density_bound (r : ℝ) (l : Word) :
    ∀ᵐ w ∂Q.toMeasure, |exp (primitive (rotated ht (reading h)) r w) * factor X l w| ≤
      exp (|r| * c) * price c l := by
  filter_upwards [accumulated_bound ht h r] with w hw
  rw [abs_mul,abs_exp]
  exact mul_le_mul (exp_le_exp.mpr ((le_abs_self _).trans hw))
    (factor_bound h _ _) (abs_nonneg _) (exp_pos _).le

theorem density_mem (r : ℝ) (l : Word) :
    MemLp (fun w => exp (primitive (rotated ht (reading h)) r w) * factor X l w) 2 Q.toMeasure := by
  have hm : MemLp (factor X l) 2 Q.toMeasure :=
    angleProduct_mem (c := fun _ : Unit => c) (X := fun _ => X) (fun _ => h) l
  refine MemLp.of_bound ((continuous_exp.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable _)).mul hm.aestronglyMeasurable) (exp (|r| * c) * price c l) ?_
  exact (density_bound ht h r l).mono fun _ hw => (Real.norm_eq_abs _).trans_le hw

def density (r : ℝ) (l : Word) : Lp ℝ 2 Q.toMeasure := (density_mem ht h r l).toLp _

theorem density_ae (r : ℝ) (l : Word) :
    ⇑(density ht h r l) =ᵐ[Q.toMeasure] fun w =>
      exp (primitive (rotated ht (reading h)) r w) * factor X l w :=
  (density_mem ht h r l).coeFn_toLp

theorem density_abs (r : ℝ) (l : Word) :
    ∀ᵐ w ∂Q.toMeasure, |density ht h r l w| ≤ exp (|r| * c) * price c l := by
  filter_upwards [density_ae ht h r l,density_bound ht h r l] with w he hb
  rwa [he]

theorem density_cons (r : ℝ) (l : Word) :
    ⇑(density ht h r ((r,())::l)) =ᵐ[Q.toMeasure]
      fun w => rotated ht (reading h) r w * density ht h r l w := by
  filter_upwards [density_ae ht h r ((r,())::l),density_ae ht h r l,rotated_ae ht (reading_ae h) r]
    with w he hd hx
  rw [he,hd,hx,Function.comp_apply,show factor X ((r,())::l) w = X (tiltField r w) * factor X l w from rfl,
    mul_left_comm]

theorem density_deriv (l : Word) (r : ℝ) :
    HasDerivAt (fun s => density ht h s l) (density ht h r ((r,())::l)) r :=
  exponential_deriv (f := factor X l) (rotated_continuous ht _) (rotated_bound ht h)
    (fun t => density_ae ht h t l) r (mul_nonneg (exp_pos _).le (price_nonneg h.nonneg _))
    (density_abs ht h r l) (density_cons ht h r l)

theorem density_continuous (l : Word) : Continuous fun s => density ht h s ((s,())::l) :=
  continuous_product (F := fun t => density ht h t l) (rotated_continuous ht _)
    (continuous_iff_continuousAt.mpr fun t => (density_deriv ht h l t).continuousAt)
    h.nonneg (rotated_bound ht h) (fun t =>
      ⟨_,mul_nonneg (exp_pos _).le (price_nonneg h.nonneg _),density_abs ht h t l⟩)
    fun t => density_cons ht h t l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Dyson
