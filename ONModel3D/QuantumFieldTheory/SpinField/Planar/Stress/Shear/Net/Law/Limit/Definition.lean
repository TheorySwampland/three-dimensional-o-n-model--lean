module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Cell.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Build
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth

/-! At a fixed physical reporting distance a, put n lattice steps
between reports. The same conversion of magnetic units is used for
the values and all six velocities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior
open NonGaussian
open Critical.Interaction (Kernel)
open QFTInfra.WightmanAxiom (JointDistribution)
open Fixed StatisticalMechanics.PhaseDiagram

namespace Limit

open Response (mesh mesh_val)

def window (W : Grid.Window) (c : ℝ) : Grid.Window where
  value y := c * W.value y
  smooth := contDiff_const.mul W.smooth
  support := by
    refine Set.Subset.trans (closure_mono ?_) W.support
    exact fun _ hy => right_ne_zero_of_mul hy

def twice (a : Spacing) : Spacing := ⟨2 * a.val,mul_pos two_pos a.property⟩

def spacing (a : Spacing) (n : ℕ) : Spacing := Dilation.mesh (twice a) (mesh (2*n))

def reciprocal (d : ℕ) (hd : 0 < d) : Spacing := ⟨(d:ℝ)⁻¹,inv_pos.mpr (Nat.cast_pos.mpr hd)⟩

theorem spacing_val (a : Spacing) {n : ℕ} (hn : 0 < n) : (spacing a n).val = a.val / n := by
  change 2 * a.val * (mesh (2*n)).val = _
  rw [mesh_val (by omega),Nat.cast_mul,Nat.cast_ofNat]
  field_simp

theorem spacing_reciprocal {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    spacing (reciprocal d hd) n = mesh (d*n) := by
  apply Subtype.ext
  rw [spacing_val _ hn,mesh_val (by positivity),Nat.cast_mul,mul_inv,div_eq_mul_inv]
  rfl

theorem spacing_vanishing (a : Spacing) : Vanishing (spacing a) := by
  refine (tendsto_const_div_atTop_nhds_zero_nat a.val).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (spacing_val a hn).symm

def conversion (ν : Grid.Law) (z : Spacing → Spacing) (a : Spacing) (n : ℕ) :=
  Grid.normalization ν n / ((spacing a n).val ^ 3 * (z (spacing a n)).val)

structure Unit (ν : Grid.Law) (z : Spacing → Spacing) (Δ c : ℝ) (m : ℕ → ℕ) : Prop where
  positive : 0 < c
  indices : StrictMono m
  convert (a : Spacing) : Tendsto (fun j => conversion ν z a (m j)) atTop
    (𝓝 (c * a.val ^ (Δ-3)))

end Limit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
