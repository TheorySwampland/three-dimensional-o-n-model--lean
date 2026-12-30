module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law.Operator.Basic

/-! Split the two records at the temperature of each row. The
common digits retain their full joint law, including the dependence
on the finite volume and on the resolution of the angles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Law

open Critical (Spacing)
open Filter UniqueCFT.Entropy
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Wave (rest)
open Equator.Plane (data)
open Planar.Recovery.Plane.Arm.Law (sum_splitWeight marginal splitWeight_nonneg splitWeight_symm)
open scoped Topology Real

export Planar.Recovery.Plane.Arm.Law (Words bits mem_bits bits_le bits_union bits_disjoint
  splitWeight FunctionSpace row row_apply norm_row seq op norm_op op_self product_bound
  op_mul op_commute op_read Outside)

variable (β : ℕ → Length.Band) (a : ℕ → Spacing) (X Y : Set ℂ) (p : Index)

abbrev mass (p : Index) (w : Words p) := UniqueCFT.Entropy.weight (data (sample (β p.1) p.2.1)) w

def reference (a : ℕ → Spacing) (X Y : Set ℂ) (p : Index) (w : Words p) : ℝ :=
  splitWeight (data (sample (β p.1) p.2.1)) (bits a X p) (bits a Y p) w

theorem reference_nonneg (w : Words p) : 0 ≤ reference β a X Y p w :=
  splitWeight_nonneg _ _ _ _

theorem reference_symm : reference β a X Y p = reference β a Y X p :=
  funext fun _ => splitWeight_symm _ _ _ _

theorem sum_reference (hd : Disjoint X Y) :
    (∑ w : Words p, reference β a X Y p w) = 1 :=
  sum_splitWeight _ (bits_le a X p) (bits_le a Y p) (bits_disjoint a X Y p hd)

theorem reference_marginal (hd : Disjoint X Y)
    (f : UniqueCFT.Entropy.Pattern (Patch.total p \ bits a X p) → ℝ) :
    (∑ w : Words p, reference β a X Y p w * f (rest (bits a X p) w)) =
      ∑ w : Words p, mass β p w * f (rest (bits a X p) w) :=
  marginal _ (bits_le a X p) (bits_le a Y p) (bits_disjoint a X Y p hd) f

variable (hd : Disjoint X Y)

def rootVector (p : Index) : Wave.Layer p :=
  WithLp.toLp 2 fun w => (√(reference β a X Y p w) : ℂ)
include hd in
theorem rootVector_norm (p : Index) : ‖rootVector β a X Y p‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  simpa only [rootVector, WithLp.ofLp_toLp, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (reference_nonneg β a X Y p _)] using sum_reference β a X Y p hd

def root : Ultra.sections Wave.Layer :=
  ⟨rootVector β a X Y,1,fun p => (rootVector_norm β a X Y hd p).le⟩

theorem root_apply (p : Index) (w : Words p) :
    (root β a X Y hd).val p w = (√(reference β a X Y p w) : ℂ) := rfl

theorem root_norm (p : Index) : ‖(root β a X Y hd).val p‖ = 1 :=
  rootVector_norm β a X Y hd p

theorem norm_root (V : Ultrafilter Index) : ‖Ultra.vector V (root β a X Y hd)‖ = 1 :=
  tendsto_nhds_unique (Ultra.norm_vector V (root β a X Y hd))
    (tendsto_const_nhds.congr fun p => (root_norm β a X Y hd p).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Law
end
