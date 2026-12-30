module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Probe
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.Linarith

/-! The finite Gram channel is eventually invertible. Applied to the
row of an observable whose state is tracked, its inverse gives the
coefficients of the wall recursion in the fixed basis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Filter Finset MeasureTheory Critical Stress NonGaussian
open Equator.Rigid (normalizedLaw normalizedKernel axialUnit)
open Selection.Network.Height
open Selection.Network.Height.Window (readings inner outer synth synth_apply dual_apply)
open Selection.Network.Eliminate (low sampleMesh sampleMesh_val invert)
open Selection.Network.Eliminate.Wall (row row_apply channel)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Plane (chamber remote)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (flow)
open ContinuousLinearMap (adjoint)
open Recursion.Hop (wideRow coefficientMap wide_coefficient)
open scoped Topology RealInnerProductSpace Ring

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ p : ℝ} {S : LatticeFamily} {R c : Spacing}
    {i : ℕ → ℕ} {hν : IsFreeBoundaryState betaChi ν} {I : Type} [Fintype I]
    (s : Radial.System Q Δ) (e : OrthonormalBasis I ℝ (low Q Δ p))

local notation "G₀" => magneticExtension (normalizedKernel Q)

/-- The same columns read at radius R. -/
def wallMap (hc : c.val ≤ R.val) (F : I → readings (chamber 0 c)) :
    low Q Δ p →L[ℝ] space Q Δ := synth e (fun j => (wallLocal hc (F j)).read s)

theorem wallMap_contract (hc : c.val ≤ R.val) (hR : R.val ≤ 1)
    (F : I → readings (chamber 0 c)) (x : low Q Δ p) :
    flow G₀ Δ R.val (wallMap s e hc F x) = synth e (inner s (hc.trans hR) ∘ F) x := by
  rw [wallMap,synth_apply,map_sum,synth_apply]
  exact sum_congr rfl fun j _ => by rw [map_smul,wall_read s hc hR]; rfl

variable {s} {X : ℕ → Ω → ℝ} {z : space Q Δ}
    (h : Tracks hν S s R i X z) (hS : IsRawField S) (hj : Joint Q) (hi : Tendsto i atTop atTop)
    (hR : R.val < 1/4096)
    (hl : Tendsto (fun n => law ν S (axialUnit hν) (sampleMesh R (i n))) atTop (𝓝 (normalizedLaw Q)))
    (hs : ∀ n, DependsOn (X n) (box (i n) : Set Site))

include h hi hR hl hj in
theorem Tracks.row_limit [FiniteDimensional ℝ (low Q Δ p)]
    (Y : I → readings (remote 0 unit)) :
    Tendsto (fun n => row e ν (i n) (fun j =>
      Window.outside hS (axialUnit hν) (sampleMesh R (i n)) (Y j))
      ⟨X n,h.bounded n,hs n⟩) atTop
      (𝓝 (adjoint (synth e (outer s ∘ Y)) (flow G₀ Δ R.val z))) := by
  rw [dual_apply]
  refine (tendsto_finsetSum univ fun j _ => (h.outside hS hj hi hR hl (Y j)).smul_const (e j)).congr
    fun n => ?_
  rw [row_apply]

private theorem inverse_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : ℕ → E →L[ℝ] E} {B : E →L[ℝ] E} {v : ℕ → E} {u : E}
    (hA : Tendsto A atTop (𝓝 B)) (hB : IsUnit B) (hv : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun n => (A n)⁻¹ʳ (v n)) atTop (𝓝 (B⁻¹ʳ u)) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hc := NormedRing.inverse_continuousAt (R := E →L[ℝ] E) hB.unit
  rw [hB.unit_spec] at hc
  exact ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E)).continuous.tendsto
    (B⁻¹ʳ,u)).comp ((hc.tendsto.comp hA).prodMk_nhds hv)

variable [FiniteDimensional ℝ (low Q Δ p)]

include h hi hR hl hj hs in
theorem Tracks.coefAt_limit (hc : c.val ≤ R.val)
    (F : I → readings (chamber 0 c)) (Y : I → readings (remote 0 unit))
    (hc₁ : c.val ≤ 1) (hclose : ‖(adjoint (synth e (outer s ∘ Y))).comp
      (synth e (inner s hc₁ ∘ F))-1‖ ≤ 1/4) :
    Tendsto (fun n => coefAt hν hS R e F Y (i n) (X n)) atTop
      (𝓝 fun j => ⟪e j,coefficientMap (wallMap s e hc F)
        (wideRow R (adjoint (synth e (outer s ∘ Y)))) z⟫) := by
  let f := synth e (inner s hc₁ ∘ F)
  let g := adjoint (synth e (outer s ∘ Y))
  have hR₁ : R.val ≤ 1 := by linarith only [hR]
  have hr : ∀ᶠ n in atTop, c.val ≤ (sampleMesh R (i n)).val*i n := by
    filter_upwards [hi.eventually_gt_atTop 0] with n hn
    rwa [sampleMesh_val R hn,div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne']
  have hC := Window.channel_limit hS (axialUnit hν) e s hl hr hc₁ F Y
  have hu : IsUnit (g.comp f) := (invert (hclose.trans (by norm_num))).1
  have ht := inverse_apply hC hu (Tracks.row_limit e h hS hj hi hR hl hs Y)
  refine tendsto_pi_nhds.mpr fun j => ?_
  rw [wide_coefficient (wallMap_contract s e hc hR₁ F)]
  refine ((innerSL ℝ (e j)).continuous.tendsto _ |>.comp ht).congr fun n => ?_
  rw [Function.comp_apply,innerSL_apply_apply]
  unfold coefAt coefficient
  rw [dite_eq_left ⟨h.bounded n,hs n⟩]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
