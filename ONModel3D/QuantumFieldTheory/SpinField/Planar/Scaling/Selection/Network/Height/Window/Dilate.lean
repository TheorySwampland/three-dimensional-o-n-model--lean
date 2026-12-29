module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Dilation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Dilation

/-! An outer reading seen from a smaller scale. Dilating it leaves the
reflected state unchanged, so its pairing with an inner reading carries
the radial flow between the two scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window

open Critical MeasureTheory QFTInfra.Foundation Stress
open Equator.Rigid (normalizedLaw normalizedKernel)
open Letter.Packet.Field.Radial
open Letter.Packet.Field.Plane (chamber remote scales remote_mem)
open Recovery.Layer.Match.Sphere (unit place_unit)
open Uniqueness.Rank.Radial.Wall.Read (space atom equal_of_reads)
open Stress.Shear.Net.Window (Atom raw radial placed reflected)
open Stress.Multiple.Expansion.Window (Block)
open Thermal.Bond.Single (action field reciprocalScale preserves)
open Eliminate (step)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : System Q Δ)

private theorem at_unit (a : Block) : a.place Δ unit 0 = a :=
  congrArg (Block.mk a.n a.l) (funext fun i => place_unit Δ (a.f i))

private theorem move (r : Spacing) (a : Block) :
    action (scales s) r (raw s.regular.products (a.place Δ unit 0)) =
      raw s.regular.products (a.place Δ r 0) := by
  rw [at_unit]
  exact Letter.Packet.Field.Plane.scale_raw s r a

theorem dilate_mem (r : Spacing) {F : Ambient Q} (hF : F ∈ exterior s 0 unit) :
    action (scales s) r F ∈ exterior s 0 r := by
  have hc : IsClosed {F : Ambient Q | action (scales s) r F ∈ exterior s 0 r} :=
    (Submodule.isClosed_topologicalClosure _).preimage (action (scales s) r).continuous
  refine Submodule.topologicalClosure_minimal (t := (exterior s 0 r).comap
    (action (scales s) r).toLinearMap) _ (Submodule.span_le.mpr ?_) hc hF
  rintro _ ⟨a,rfl⟩
  change action (scales s) r (reflected s.regular.products Δ 0 unit a) ∈ exterior s 0 r
  rw [show action (scales s) r (reflected s.regular.products Δ 0 unit a) =
    reflected s.regular.products Δ 0 r a from move s r (a.val.invert Δ)]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a,rfl⟩)

theorem outward_dilate (r : Spacing) (F : exterior s 0 unit) :
    outward s 0 r ⟨_,dilate_mem s r F.property⟩ = outward s 0 unit F := by
  apply equal_of_reads s.geometry.conformal
  intro w
  have hp (t : Spacing) : placed s.regular.products Δ 0 t (atom w) ∈ interior Q 0 t := by
    change _ ∈ Stress.Shear.Net.localSpace (normalizedLaw Q) 0 t.val
    rw [Stress.Shear.Net.Window.placed_total s.regular s.moments Δ 0 t]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨atom w,rfl⟩)
  have h₁ := pairing s 0 r ⟨_,hp r⟩ ⟨_,dilate_mem s r F.property⟩
  have h₂ := pairing s 0 unit ⟨_,hp unit⟩ F
  rw [inward_single s 0 r ⟨_,hp r⟩ (atom w) rfl] at h₁
  rw [inward_single s 0 unit ⟨_,hp unit⟩ (atom w) rfl] at h₂
  rw [real_inner_comm,← h₁,real_inner_comm (radial _ _ _) (outward s 0 unit F),← h₂]
  change ⟪placed s.regular.products Δ 0 r (atom w),action (scales s) r F.val⟫ = _
  rw [show placed s.regular.products Δ 0 r (atom w) =
    action (scales s) r (placed s.regular.products Δ 0 unit (atom w)) from (move s r _).symm]
  exact (action (scales s) r).inner_map_map _ _

/-- The outer reading is taken at a radius larger by the factor 1/t. -/
theorem pair_dilate {c t : Spacing} (hc : c.val ≤ 1) (ht : t.val ≤ 1)
    (X : readings (chamber 0 c)) (Y : readings (remote 0 unit)) :
    ⟪action (scales s) (reciprocalScale t) (ambient Q _ Y),ambient Q _ X⟫ =
      ⟪outer s Y,step Q Δ t.val (inner s hc X)⟫ := by
  have hu : unit.val = (reciprocalScale t).val * t.val := (inv_mul_cancel₀ t.property.ne').symm
  have h := crossed s 0 hu ht ⟨_,inner_mem s hc X⟩
    ⟨_,dilate_mem s (reciprocalScale t) (outer_mem s Y)⟩
  rw [outward_dilate s (reciprocalScale t) ⟨_,outer_mem s Y⟩] at h
  rw [real_inner_comm,real_inner_comm (step Q Δ t.val (inner s hc X))]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window
end
