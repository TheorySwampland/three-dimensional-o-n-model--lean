module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Shift.Strong
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Motion
import Mathlib.Tactic.FunProp

/-! The translated mode has a continuous strong velocity on a
neighborhood of zero. At zero the velocity is the bounded raising
operator for the chosen compression radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Shift

open Critical Filter Metric MeasureTheory
open QFTInfra.Foundation (Point Config radius)
open QFTInfra.CFT (axis)
open Equator.Rigid (normalizedKernel)
open Equator.Rigid.Special
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Plane
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (Regular Deep raised lowered raised_lift lowered_lift
  move_K_one transverse_bound Word vector inner_vector_ext)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {r a R : Spacing}
    (s : Radial.System Q Δ) (j : Vertex.Joint Q)
local notation "K₁" => Stress.magneticExtension (normalizedKernel Q)

open Vertex (unit chart)

private theorem continuous_move (r : Spacing) (v : space Q Δ) :
    Continuous (fun x : Point 2 => chart s j x r v) := by
  have h : Continuous (fun x : Point 2 => Vertex.insertion s j v x r) := by
    refine continuous_iff_seqContinuous.mpr fun a b ha => ?_
    exact Selection.Return.Local.Response.insertion_tendsto s j v ha
  have hh : Continuous (fun x => r.val^3 • Vertex.insertion s j v x r) :=
    (continuous_const (y := r.val^3)).smul h
  simpa only [Vertex.insertion,smul_inv_smul₀ (pow_pos r.property 3).ne'] using hh

theorem curve (hr : Regular r.val) (i : Fin 3) (v : space Q Δ) :
    ∃ g : ℝ → space Q Δ, Continuous g ∧ g 0 = raised K₁ Δ hr.radius i v ∧
      ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt
        (fun u : ℝ => transport s j (u • axis i) r unit v) (g t) t := by
  obtain ⟨a,ha,ha'⟩ := larger hr
  let X := chart s j 0 r v
  let Y (t : ℝ) := Interior.shift s (t • axis i) X
  let F := fun t => Interior.read s unit (Y t)
  let g := fun t => Interior.speed (Q := Q) (Δ := Δ) unit ha' i (Interior.read s a (Y t))
  have hx : X ∈ Radial.interior Q 0 r := Vertex.chart_inside s 0 r j v
  have hY (t : ℝ) : Y t = chart s j (t • axis i) r v := Mode.shifted s _ _ _
  have hY₀ : Y 0 = X := by rw [hY,zero_smul]
  have hc : Continuous Y := by
    rw [show Y = fun t : ℝ => chart s j (t • axis i) r v from funext hY]
    exact (continuous_move s j r v).comp (continuous_id.smul continuous_const)
  have hg : Continuous g :=
    (Interior.speed (Q := Q) (Δ := Δ) unit ha' i).continuous.comp
      ((Interior.read s a).continuous.comp hc)
  have hu : ∀ᶠ t in 𝓝 (0:ℝ), Y t ∈ Radial.interior Q 0 a := by
    have hh : Continuous (fun t : ℝ => r.val + radius (t • axis (d := 2) i)) :=
      continuous_const.add (Stress.Geometry.continuous_radius.comp (continuous_id.smul continuous_const))
    have he : r.val + radius ((0:ℝ) • axis (d := 2) i) < a.val := by simpa [radius] using ha
    exact ((hh.tendsto 0).eventually_lt_const he).mono fun t ht => Interior.shift_ball s ht.le hx
  have hd : ∀ᶠ t in 𝓝 (0:ℝ), ∀ b : Word,
      HasDerivAt (fun u => ⟪vector K₁ Δ b,F u⟫) ⟪vector K₁ Δ b,g t⟫ t :=
    hu.mono fun t ht b => Interior.speed_at s unit ha' i (r := a) (one_mul _).symm X t ht b
  refine ⟨g,hg,?_,?_⟩
  · apply inner_vector_ext
    intro b
    have hv : Y 0 ∈ Radial.interior Q 0 r := hY₀.symm ▸ hx
    have hw := Interior.speed_at s unit hr i (r := r) (one_mul _).symm X 0 hv b
    have he : Interior.read s r X = v := (Interior.read_ball s r ⟨X,hx⟩).trans
      (Vertex.chart_inward s 0 r j v)
    have hm : Interior.speed (Q := Q) (Δ := Δ) unit hr i (Interior.read s r (Y 0)) =
        raised K₁ Δ hr.radius i v := by
      rw [hY₀,he,Interior.speed,_root_.smul_apply]
      change (1:ℝ)⁻¹ • _ = _
      rw [inv_one,one_smul]
    rw [real_inner_comm,real_inner_comm (vector K₁ Δ b)]
    exact ((hd.self_of_nhds b).unique hw).trans (congrArg (inner ℝ (vector K₁ Δ b)) hm)
  have hf : F = fun u : ℝ => transport s j (u • axis i) r unit v := by
    funext t
    dsimp only [F]
    rw [hY]
    rfl
  rw [← hf]
  exact strong hg hd

theorem velocity (hr : Regular r.val) (i : Fin 3) (v : space Q Δ) :
    HasDerivAt (fun t : ℝ => transport s j (t • axis i) r unit v)
      (raised K₁ Δ hr.radius i v) 0 := by
  obtain ⟨g,_,he,hg⟩ := curve s j hr i v
  rw [← he]
  exact hg.self_of_nhds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Shift
end
