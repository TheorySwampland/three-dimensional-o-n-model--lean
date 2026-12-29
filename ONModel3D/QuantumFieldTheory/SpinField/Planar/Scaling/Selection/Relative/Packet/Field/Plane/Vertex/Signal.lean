module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Correction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Linear
import Mathlib.Analysis.Normed.Group.Tannery

/-! The far-field functional of the lifted regular potential is
the one already calibrated by the low-energy word experiment.
Pass to all layers using the same spatial majorant at every point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical MeasureTheory Filter Stress
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point Config)
open Stress.Shear.Net.Window (Atom placed reflected radial)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)

open QFTInfra.Foundation (radius)
open Stress.Insertion.Radial (Lowest Eigen)
open Annulus.Symmetry (fixedEigen mem_eigen)
open Reference Meet.Reading
open LocalTest (regular)
open Low (Observation Setup)
open Meet.Restart.Layer (slice_summable slice_hasSum)
local notation "G" => magneticExtension (normalizedKernel Q)
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ} {v : Model Q Δ m A} (h : Joint Q) {z : space Q Δ}

theorem finite_signal (a : Observation v 3 z)
    (hz : z ∈ fixedEigen v.system v.orthogonal 3) (hl : Lowest z)
    {n : ℕ} {F : regular v.fixed} (hF : Localized n F) :
    Tendsto (fun x : Point 2 => radius x^6 * ⟪insertion v.system h z x unit,lift v F.val⟫)
      (comap radius atTop) (𝓝 (a.read F)) := by
  obtain ⟨f,hf⟩ := v.representative F hF
  have he : response v.system h z (Model.ball n) (lift v F.val) = a.read F := by
    rw [exact_lift v hf,response_local,a.local_read hf,Real.rpow_ofNat,real_inner_comm]
    rfl
  rw [← he]
  exact distant_read v.system h v.orthogonal hz hl (supported v hF)

theorem signal (a : Observation v 3 z)
    (hz : z ∈ fixedEigen v.system v.orthogonal 3) (hl : Lowest z)
    (F : regular v.fixed) :
    Tendsto (fun x : Point 2 => radius x^6 * ⟪insertion v.system h z x unit,lift v F.val⟫)
      (comap radius atTop) (𝓝 (a.read F)) := by
  let B (x : Point 2) : Hilbert v.q →L[ℝ] ℝ :=
    (radius x^6 • innerSL ℝ (insertion v.system h z x unit)).comp (lift v)
  let k (n : ℕ) := (piece F n).val
  have hb : Summable (fun n => ((6:ℝ)^6 * ‖z‖) * (Orbit.weight 6 n * ‖k n‖)) :=
    (slice_summable v.fixed F 6).mul_left _
  have ht : Tendsto (fun x => ∑' n, B x (k n)) (comap radius atTop)
      (𝓝 (∑' n, a.read (piece F n))) := by
    refine tendsto_tsum_of_dominated_convergence hb
      (fun n => finite_signal h a hz hl (piece_local F n)) (Eventually.of_forall fun x n => ?_)
    rw [Real.norm_eq_abs]
    exact local_cost h v a.mode hl (piece_local F n) x
  rw [(a.controlled.read_sum F).tsum_eq] at ht
  exact ht.congr fun x => ((B x).hasSum (slice_hasSum v.fixed F)).tsum_eq

variable {r : ℕ} (b : Setup v r) (u : Fin r → ℝ)

theorem lowest : Lowest (b.state u) := by
  intro j f
  simp only [Low.Setup.state,sum_inner,real_inner_smul_left,fun i => b.primary i j f,mul_zero,Finset.sum_const_zero]

theorem calibrated :
    Tendsto (fun x : Point 2 => radius x^6 *
        ⟪insertion v.system h (b.state u) x unit,lift v (b.potential u).val⟫)
      (comap radius atTop) (𝓝 (‖b.state u‖^2)) := by
  have ht := tendsto_finsetSum Finset.univ fun i _ =>
    (signal h (b.reading i) (b.mode i) (b.primary i) (b.potential u)).const_mul (u i)
  have he : ‖b.state u‖^2 = ∑ i, u i * u i := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rhs; unfold Low.Setup.state
    rw [inner_sum]
    simp only [real_inner_smul_right,b.state_read]
  rw [he]
  simp only [b.read_top] at ht
  refine ht.congr fun x => ?_
  rw [Low.Setup.state,insertion,map_sum,Finset.smul_sum,sum_inner,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul,smul_comm,real_inner_smul_left,mul_left_comm]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
