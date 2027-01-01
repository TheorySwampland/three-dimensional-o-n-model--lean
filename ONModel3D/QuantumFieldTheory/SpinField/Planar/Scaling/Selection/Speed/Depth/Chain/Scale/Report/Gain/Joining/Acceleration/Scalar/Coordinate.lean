module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Hull

/-! The two real coordinates are contractions. Their
linearity can be read on arbitrary dual test vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar

open Filter
open scoped Topology

open Complex
open scoped ComplexConjugate

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def first (z : Hull E) := (pair_surjective z).choose

def second (z : Hull E) := (pair_surjective z).choose_spec.choose

theorem restore (z : Hull E) : pair (first z) (second z) = z :=
  (pair_surjective z).choose_spec.choose_spec

theorem read_first (z : Hull E) (f : Test E) : f (first z) = (z.val f).re := by
  have hh := pair_apply (first z) (second z) f
  rw [restore] at hh
  simp [hh]

theorem read_second (z : Hull E) (f : Test E) : f (second z) = (z.val f).im := by
  have hh := pair_apply (first z) (second z) f
  rw [restore] at hh
  simp [hh]

theorem coordinate_bound (z : Hull E) {x : E}
    (h : ∀ f : Test E, |f x| ≤ ‖z.val f‖) : ‖x‖ ≤ ‖z‖ := by
  obtain ⟨f,hf,hx⟩ := exists_dual_vector'' ℝ x
  refine le_trans (le_of_eq (show ‖x‖ = |f x| by rw [show f x = ‖x‖ from hx,abs_norm])) ?_
  exact (h f).trans ((z.val.le_opNorm f).trans (mul_le_of_le_one_right (norm_nonneg _) hf))

theorem first_norm (z : Hull E) : ‖first z‖ ≤ ‖z‖ :=
  coordinate_bound z fun f => by rw [read_first]; exact abs_re_le_norm _

theorem second_norm (z : Hull E) : ‖second z‖ ≤ ‖z‖ :=
  coordinate_bound z fun f => by rw [read_second]; exact abs_im_le_norm _

def real (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Hull E →L[ℝ] E :=
  LinearMap.mkContinuous
   ({ toFun := first
      map_add' := fun x y => dual_ext fun f => by
        rw [map_add,read_first,read_first,read_first]
        rfl
      map_smul' := fun c x => dual_ext fun f => by
        rw [map_smul,read_first,read_first]
        change (c • x.val f).re = c * (x.val f).re
        simp [Complex.real_smul] } : Hull E →ₗ[ℝ] E)
    1 (fun z => le_trans (first_norm z) (le_of_eq (one_mul _).symm))

def imag (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Hull E →L[ℝ] E :=
  LinearMap.mkContinuous
   ({ toFun := second
      map_add' := fun x y => dual_ext fun f => by
        rw [map_add,read_second,read_second,read_second]
        rfl
      map_smul' := fun c x => dual_ext fun f => by
        rw [map_smul,read_second,read_second]
        change (c • x.val f).im = c * (x.val f).im
        simp [Complex.real_smul] } : Hull E →ₗ[ℝ] E)
    1 (fun z => le_trans (second_norm z) (le_of_eq (one_mul _).symm))

theorem read_real (z : Hull E) (f : Test E) : f (real E z) = (z.val f).re :=
  read_first z f

theorem read_imag (z : Hull E) (f : Test E) : f (imag E z) = (z.val f).im :=
  read_second z f


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar
end
