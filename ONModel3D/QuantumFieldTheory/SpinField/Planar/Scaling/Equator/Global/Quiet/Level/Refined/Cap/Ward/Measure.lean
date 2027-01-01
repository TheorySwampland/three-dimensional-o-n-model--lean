module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Moment
import Mathlib.Tactic.Positivity

/-! The fourth-moment bound of a cubic insertion is uniform in the
center. Its pullback to the original magnetic law remains measurable
inside the same open time slab. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward

open Critical MeasureTheory Filter
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane.Footprint (planeLift)
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Plane
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Equator.Rigid (normalizedLaw)
open Planar.Recovery.Strong.Magnetic (evaluate info_mono)
open scoped Topology ENNReal RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (T : Component Q Δ)
local notation "μ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)

theorem scale_info (c : ℝ) (U : Set (Point 2)) :
    @Measurable (Field 2) (Field 2) (Planar.Recovery.Strong.Magnetic.info U)
      (Planar.Recovery.Strong.Magnetic.info U) (fun ω => c • ω) := by
  unfold Planar.Recovery.Strong.Magnetic.info
  apply measurable_comap_iff.mpr
  let _ : MeasurableSpace (Field 2) := Planar.Recovery.Strong.Magnetic.info U
  exact Measurable.of_eval fun f => measurable_const.mul (evaluate f.property.1 f.property.2)

theorem chamber_central (r : Spacing) (y : ℂ) :
    chamber (planeLift y) r ⊆ central r.val := by
  intro x hx
  have ht := (norm_le_pi_norm (x-planeLift y) 0).trans_lt
    ((Collision.norm_le_radius _).trans_lt hx)
  change ‖x 0 - 0‖ < r.val at ht
  rw [sub_zero,Real.norm_eq_abs] at ht
  exact abs_lt.mp ht

namespace Component

def cost (r : Spacing) :=
  (r.val^3)⁻¹ * lpNorm (Vertex.realize T.system T.joint T.vector) 4 μ

theorem slot (r : Spacing) (y : ℂ) :
    ∃ Z : Fourth Q, pull Q (T.insertion r y) = -(lower Q Z) ∧
      ‖Z‖ = T.cost r ∧ AEStronglyMeasurable[Planar.Recovery.Strong.Magnetic.info
        (central r.val)] Z Q.toMeasure := by
  let Y := Vertex.insertion T.system T.joint T.vector (planeLift y) r
  let g := fun ω : Field 2 => gain Q • ω
  have hg : MeasurePreserving g Q.toMeasure μ := Sphere.scale_law Q (gain Q)
  have hY : MemLp Y 4 μ := by
    simpa only [Nat.cast_ofNat] using Vertex.insertion_moment T.system T.joint T.eigen
      (p := 4) (by decide) (planeLift y) r
  have ha := hY.comp_measurePreserving hg
  let Z := ha.toLp _
  have hz : ⇑Z =ᵐ[Q.toMeasure] ⇑Y ∘ g := ha.coeFn_toLp
  have hw : pull Q Y = lower Q Z :=
    Lp.ext ((Lp.coeFn_compMeasurePreserving Y hg).trans (hz.symm.trans (lower_ae _).symm))
  refine ⟨Z,by rw [insertion,map_neg,← hw],?_,?_⟩
  · rw [show ‖Z‖ = (eLpNorm (⇑Y ∘ g) 4 Q.toMeasure).toReal from Lp.norm_toLp _ ha,
      eLpNorm_comp_measurePreserving hY.aestronglyMeasurable hg,toReal_eLpNorm]
    simpa only [Y,cost,Nat.cast_ofNat] using Vertex.insertion_cost T.system T.joint T.vector 4
      (planeLift y) r
  have hr : AEStronglyMeasurable[Planar.Recovery.Strong.Magnetic.info (central r.val)] Y μ :=
    ((chamber_mem T.system _ _ Y).mp
      (Vertex.insertion_inside T.system T.joint T.vector _ _)).mono
        (info_mono (chamber_central r y))
  obtain ⟨f,hf,he⟩ := hr
  exact ⟨f ∘ g,hf.comp_measurable (scale_info (gain Q) _),
    hz.trans (hg.quasiMeasurePreserving.ae_eq_comp he)⟩

end Component

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward
end
