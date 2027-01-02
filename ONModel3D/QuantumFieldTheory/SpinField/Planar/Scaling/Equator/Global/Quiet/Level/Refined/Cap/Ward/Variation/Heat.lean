module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Variation.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Shift.Adjoint
import Mathlib.Tactic.Linarith

/-! Radial heat is strongly continuous away from the origin. The dense
packet derivative is enough because every admissible heat operator
is contractive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Variation

open Critical Filter Set
open QFTInfra.Foundation (Point)
open QFTInfra.CFT (axis)
open Selection.Letter.Packet.Field
open Plane.Vertex (unit)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Equator.Rigid (normalizedKernel)
open Stress.Insertion.Radial (UnitRadius Regular flow flow_mul flow_symm flow_contract
  raised lowered raised_lift lift_raw shrink_raw transverse_bound flow_lift S_deriv
  lift_shrink shrink_mul dense_lift)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ a m k t : ℝ} {l : Spacing}
    (s : Radial.System Q Δ) (j : Plane.Vertex.Joint Q)
local notation "E" => space Q Δ
local notation "K₁" => Stress.magneticExtension (normalizedKernel Q)
local notation "L₀" => 𝓝[≠] (0:ℝ)

open Stress.Insertion.Radial (Raw)
variable {p : ℝ → ℝ}

include s in
theorem heat_raw (ha : UnitRadius a) (hp : Tendsto p L₀ (𝓝 a))
    (hl : ∀ᶠ t in L₀, UnitRadius (p t)) (z : Raw) :
    Tendsto (fun t => flow K₁ Δ (p t) (Stress.Insertion.Radial.lift K₁ Δ z))
      L₀ (𝓝 (flow K₁ Δ a (Stress.Insertion.Radial.lift K₁ Δ z))) := by
  have h₁ : Tendsto (fun t => Real.log (p t/a)) L₀ (𝓝 0) := by
    simpa only [div_self ha.1.ne',Real.log_one] using
      (hp.div_const a).log (div_pos ha.1 ha.1).ne'
  have hc := s.geometry.conformal
  have hb := s.geometry.bounded
  have he := ((S_deriv hc ha z).continuousAt.tendsto).comp h₁
  rw [Real.exp_zero,one_mul] at he
  rw [flow_lift hc hb ha]
  refine he.congr' ?_
  filter_upwards [hl] with t ht
  rw [Function.comp_apply,Real.exp_log (div_pos ht.1 ha.1),div_mul_cancel₀ _ ha.1.ne',
    flow_lift hc hb ht]

include s in
theorem heat (ha : UnitRadius a) (hp : Tendsto p L₀ (𝓝 a))
    (hl : ∀ᶠ t in L₀, UnitRadius (p t)) :
    Strong (fun t => flow K₁ Δ (p t)) (flow K₁ Δ a) := by
  intro x
  have hc := s.geometry.conformal
  have hb := s.geometry.bounded
  have hd {t : ℝ} (ht : UnitRadius t) (x y : E) :
      dist (flow K₁ Δ t x) (flow K₁ Δ t y) ≤ dist x y := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact flow_contract hc hb ht _
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨_,⟨z,rfl⟩,hz⟩ := Metric.mem_closure_iff.mp ((dense_lift K₁ Δ) x)
    (ε/3) (by positivity)
  let y := Stress.Insertion.Radial.lift K₁ Δ z
  filter_upwards [hl,Metric.tendsto_nhds.mp (heat_raw s ha hp hl z) (ε/3) (by positivity)]
    with t ht hu
  have hy : dist x y < ε/3 := hz
  refine (dist_triangle _ (flow K₁ Δ (p t) y) _).trans_lt ?_
  have he := dist_triangle (flow K₁ Δ (p t) y) (flow K₁ Δ a y) (flow K₁ Δ a x)
  have hv := hd ha y x
  rw [dist_comm y x] at hv
  change dist (flow K₁ Δ (p t) y) (flow K₁ Δ a y) < ε/3 at hu
  linarith only [hd ht x y,he,hv,hy,hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Variation
end
