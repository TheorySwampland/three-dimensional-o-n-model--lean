module

public import ONModel3D.StatisticalMechanics.Cylinder.Vacuum.Space

/-! Factor the transfer through the continuous representatives of its
square-integrable images. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Vacuum

open MeasureTheory
open FixedCenter.Large
open scoped InnerProductSpace ComplexConjugate

variable {N L : ℕ+} {β r : ℝ}

/-- Evaluation of the transfer gives a continuous representative for each
square-integrable input. -/
def smooth (N L : ℕ+) (β : ℝ) : Space N L →L[ℂ] Wave N L :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun s => ⟪column N L β s, f⟫_ℂ,
        (column N L β).continuous.inner continuous_const⟩
      map_add' := fun f g => ContinuousMap.ext fun s => inner_add_right (𝕜 := ℂ) (column N L β s) f g
      map_smul' := fun c f => ContinuousMap.ext fun s => inner_smul_right (column N L β s) f c }
    ‖column N L β‖ fun f => (ContinuousMap.norm_le _ (by positivity)).mpr fun s =>
      (norm_inner_le_norm (𝕜 := ℂ) (column N L β s) f).trans
        (mul_le_mul_of_nonneg_right ((column N L β).norm_coe_le_norm s) (norm_nonneg _))

theorem smooth_apply (β : ℝ) (f : Space N L) (s : Layer N L) :
    smooth N L β f s = ⟪column N L β s, f⟫_ℂ := rfl

theorem smooth_lift (β : ℝ) (f : Wave N L) : smooth N L β (lift f) = B N L β f :=
  ContinuousMap.ext fun s => inner_column β s f

/-- Hilbert realization of the transfer, with the same kernel. -/
def T (N L : ℕ+) (β : ℝ) : Space N L →L[ℂ] Space N L := lift.comp (smooth N L β)

theorem T_apply (β : ℝ) (f : Space N L) : T N L β f = lift (smooth N L β f) := rfl

theorem T_lift (β : ℝ) (f : Wave N L) : T N L β (lift f) = lift (B N L β f) := by
  rw [T_apply, smooth_lift]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Vacuum
end
