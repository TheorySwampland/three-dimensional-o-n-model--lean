module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Row
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Joint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Rate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Probe
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Ring

/-! Fixed finite magnetic rows have a continuous cross Gram operator on
the true cluster set. The matrix entries are products of the separated
kernel with the radial reflection factors at the dimension of each law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Template.Gram

open Critical MeasureTheory NonGaussian Stress
open Stress.Insertion.Radial (Word vector inner_vector pairing spin)
open Equator.Law (dimension continuousOn_dimension)
open Equator.Rigid (Measured normalizedKernel line continuousOn_line Growth)
open Letter.Packet.Field.Radial (of_measured)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Uniqueness.Rank.Radial.Projection (combine)
open Eliminate (Label pointVector realize realize_apply)
open InnerProductSpace (rankOne rankOne_apply)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p)

include hν hS hp hw
theorem point (v w : Word) :
    Continuous (fun x : ↥(clusterLaws ν S p) =>
      ⟪vector (magneticExtension (normalizedKernel x.val)) (dimension p x.val) v,
        vector (magneticExtension (normalizedKernel x.val)) (dimension p x.val) w⟫_ℝ) := by
  let D := ↥(clusterLaws ν S p)
  obtain ⟨_, hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hline : Continuous (fun x : D => line x.val 1) :=
    (continuousOn_line hν hS hp one_pos).domRestrict
  have hu : Continuous (fun x : D => (Real.sqrt (line x.val 1))⁻¹) :=
    hline.sqrt.inv₀ fun x => (Real.sqrt_pos.mpr (hg.unit hν hS hp x.property)).ne'
  have hK := (Equator.Magnetic.continuousOn_kernel hν hS hp (Fin.append v.label w.label)
    (v.joint_distinct w)).domRestrict
  have hΔ : Continuous (fun x : D => dimension p x.val) :=
    (continuousOn_dimension hν hS hp).domRestrict
  have hs : Continuous (fun x : D => v.scale (dimension p x.val)) := by
    unfold Word.scale
    exact continuous_finsetProd _ fun i _ =>
      (Real.continuous_const_rpow (Geometry.radius_pos (v.nonzero i)).ne').comp (hΔ.const_mul 2)
  refine ((hs.inv₀ fun x => (v.scale_pos (dimension p x.val)).ne').mul
    ((hu.pow (v.length+w.length)).mul hK)).congr fun x => ?_
  have h := of_measured hν hS hp hw x.property
  rw [inner_vector h.geometry.conformal, pairing, spin, magneticExtension_spin]
  rfl

variable {Q : FieldLaw 2} {Δ a b : ℝ} {W : Submodule ℝ (space Q Δ)}
    [FiniteDimensional ℝ W] {κ : Type} [Fintype κ] (e : OrthonormalBasis κ ℝ W)
    (c d : κ → Label a b →₀ ℝ)

private theorem row (f g : Label a b →₀ ℝ) :
    Continuous (fun x : ↥(clusterLaws ν S p) =>
      ⟪combine (pointVector x.val (dimension p x.val)) f,
        combine (pointVector x.val (dimension p x.val)) g⟫_ℝ) := by
  simp only [combine, Finsupp.sum, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine continuous_finsetSum _ fun v _ => continuous_finsetSum _ fun w _ => ?_
  exact ((point hν hS hp hw w.val v.val).const_mul (f w)).const_mul (g v)

omit [FiniteDimensional ℝ W] in
theorem entry (i j : κ) :
    Continuous (fun x : ↥(clusterLaws ν S p) =>
      ⟪realize e d x.val (dimension p x.val) (e i),
        realize e c x.val (dimension p x.val) (e j)⟫_ℝ) := by
  classical
  refine (row hν hS hp hw (d i) (c j)).congr fun x => ?_
  rw [realize_apply, realize_apply]
  simp only [e.inner_eq_ite, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- Operator norm continuity on the fixed finite-dimensional domain. -/
theorem continuous :
    Continuous (fun x : ↥(clusterLaws ν S p) =>
      (realize e d x.val (dimension p x.val)).adjoint.comp
        (realize e c x.val (dimension p x.val))) := by
  have he (x : ↥(clusterLaws ν S p)) :
      (realize e d x.val (dimension p x.val)).adjoint.comp (realize e c x.val (dimension p x.val)) =
        ∑ i, ∑ j,
          ⟪combine (pointVector x.val (dimension p x.val)) (d i),
            combine (pointVector x.val (dimension p x.val)) (c j)⟫_ℝ •
            rankOne ℝ (e i) (e j) := by
    refine ContinuousLinearMap.ext fun y => ext_inner_left ℝ fun z => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      realize_apply, realize_apply]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      sum_apply, smul_apply, rankOne_apply, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm z (e i)]
    ring
  have ht (i j : κ) : Continuous (fun x : ↥(clusterLaws ν S p) =>
      ⟪combine (pointVector x.val (dimension p x.val)) (d i),
        combine (pointVector x.val (dimension p x.val)) (c j)⟫_ℝ •
        rankOne ℝ (e i) (e j)) :=
    (row hν hS hp hw (d i) (c j)).smul continuous_const
  exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ht i j).congr fun x => (he x).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Template.Gram
end
