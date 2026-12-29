module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Signal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At a large distance the insertion of a low primary measures its
own reading of any regular potential. One polynomial price of the
layers bounds the measurement at every point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical MeasureTheory Filter Stress Reference Meet.Reading
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point Config radius)
open Letter.Packet.Field Letter.Packet.Field.Plane.Vertex
open Letter.Packet.Field.Low (Observation Outer)
open Letter.Packet.Field.Plane (lift lift_norm)
open Stress.Insertion.Radial (Eigen Lowest)
open Annulus.Symmetry (fixedEigen mem_eigen)
open Annulus.Symmetry.Physical.Translation (shift)
open Stress.Fixed.Construction.Mesh.Root (embed)
open LocalTest (regular)
open Meet.Restart.Layer (slice_summable slice_hasSum)
open scoped Topology RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {F : regular v.fixed} {z : space Q Δ} (h : Joint Q)
local notation "G" => magneticExtension (normalizedKernel Q)

theorem layer_cost (h₀ : 0 ≤ d) (hd : d ≤ 3)
    (hz : Eigen G Δ d z) (hl : Lowest z) {n : ℕ} (hF : Localized n F) (x : Point 2) :
    |radius x^(2*d) * ⟪insertion v.system h z x unit,lift v F.val⟫| ≤
      ((6:ℝ)^6 * ‖z‖) * (Orbit.weight 6 n * ‖F.val‖) := by
  have hb : 2 * (Model.ball n).val + 2 ≤ 6 * ((n:ℝ)+1) := by
    change 2*(2*((n:ℝ)+1))+2 ≤ _
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hh : 0 < (Model.ball n).val := (Model.ball n).property
  refine (far_cost v.system h h₀ hd hz hl (supported v hF) x).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb 6)
    (norm_nonneg z)) (lift_norm v F.val) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow,Orbit.weight]
  ring

theorem signal_low (a : Observation v d z) (h₀ : 0 ≤ d)
    (hz : z ∈ fixedEigen v.system v.orthogonal d) (hl : Lowest z) (F : regular v.fixed) :
    Tendsto (fun x : Point 2 => radius x^(2*d) *
        ⟪insertion v.system h z x unit,lift v F.val⟫)
      (comap radius atTop) (𝓝 (a.read F)) := by
  let B (x : Point 2) : Hilbert v.q →L[ℝ] ℝ :=
    (radius x^(2*d) • innerSL ℝ (insertion v.system h z x unit)).comp (lift v)
  let k (n : ℕ) := (piece F n).val
  have hb : Summable (fun n => ((6:ℝ)^6 * ‖z‖) * (Orbit.weight 6 n * ‖k n‖)) :=
    (slice_summable v.fixed F 6).mul_left _
  have hf (n : ℕ) : Tendsto (fun x => B x (k n)) (comap radius atTop)
      (𝓝 (a.read (piece F n))) := by
    obtain ⟨f,hf⟩ := v.representative _ (piece_local F n)
    have he : answer v.system h d z (Model.ball n) (lift v (piece F n).val) =
        a.read (piece F n) := by
      rw [exact_lift v hf,answer_local,a.local_read hf,real_inner_comm]
      rfl
    rw [← he]
    exact distant_low v.system h v.orthogonal a.low hz hl (supported v (piece_local F n))
  have ht : Tendsto (fun x => ∑' n, B x (k n)) (comap radius atTop)
      (𝓝 (∑' n, a.read (piece F n))) := by
    refine tendsto_tsum_of_dominated_convergence hb hf (Eventually.of_forall fun x n => ?_)
    rw [Real.norm_eq_abs]
    exact layer_cost h h₀ a.low (mem_eigen.mp hz.1) hl (piece_local F n) x
  rw [(a.controlled.read_sum F).tsum_eq] at ht
  exact ht.congr fun x => ((B x).hasSum (slice_hasSum v.fixed F)).tsum_eq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
