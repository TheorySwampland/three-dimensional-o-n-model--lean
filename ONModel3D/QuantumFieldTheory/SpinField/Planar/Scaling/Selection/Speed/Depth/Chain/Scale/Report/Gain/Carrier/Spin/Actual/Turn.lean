module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Reindex
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Space.Matrix

/-! The signed permutations of sites and colors act on a tracked state
by the matching isometry of the radial space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Filter Finset MeasureTheory Critical Stress NonGaussian
open Equator.Rigid (normalizedLaw axialUnit)
open Recovery.Strong.Mesh (field)
open Recovery.Letter.Restart.Symmetry (Group3 site point point_linear embed_site site_box spin)
open Meet.Restart.Tagged.Omit (transform spatial internal)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Plane (chamber remote chamber_mem)
open Selection.Letter.Packet.Field.Plane.Projection (pull_read)
open Selection.Letter.Packet.Field.Annulus.Symmetry (action action_radial pull pull_reflected
  transform_info radius_point average average_apply)
open Uniqueness.Rank.Radial.Wall.Read (space equal_of_reads)
open Stress.Fixed.Construction.Mesh.Root (embed)
open scoped Topology RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ : ℝ} {hν : IsFreeBoundaryState betaChi ν}
    {S : LatticeFamily} {s : Radial.System Q Δ} {R : Spacing} {i : ℕ → ℕ}
    {X : ℕ → Ω → ℝ} {z : space Q Δ}

private theorem color_one (x : SpinSpace 2) : color 1 x = x := by
  refine PiLp.ext fun j => ?_
  refine (color_apply 1 x j).trans ?_
  change (if false then (-1:ℝ) else 1)*x j = x j
  simp

private theorem transform_unit (ω : Field 2) : transform 1 ω = ω := by
  refine ContinuousLinearMap.ext fun f => congrArg ω ?_
  apply SchwartzMap.ext
  intro x
  change color 1 (f ((point 1).symm x)) = f x
  rw [color_one,map_one]
  rfl

theorem field_turn (hS : IsRawField S) (u : Spacing → Spacing) (a : Spacing) (g : Group3) (σ : Ω) :
    field S u a (turn g⁻¹ σ) = transform g (field S u a σ) := by
  have ht := (lattice_scaled hS u a).2
  symm
  apply ContinuousLinearMap.ext
  intro f
  have hh := (site g.1).hasSum_iff.mpr (ht σ (spatial g.1 (internal g.2 f)))
  refine (hh.congr_fun ?_).unique (ht (turn g⁻¹ σ) f)
  intro x
  have he : a.val • embed (site g.1 x) = point_linear g.1 (a.val • embed x) := by
    rw [map_smul,embed_site]
    rfl
  symm
  change _ * ⟪color g.2 (f ((point_linear g.1).symm (a.val • embed (site g.1 x)))),
      (σ (site g.1 x)).val⟫ =
    _ * ⟪f (a.val • embed x),color g.2⁻¹ (σ (site (g.1⁻¹)⁻¹ x)).val⟫
  rw [he,LinearIsometryEquiv.symm_apply_apply,inv_inv]
  conv_rhs => rw [← (color g.2).inner_map_map,← color_mul,mul_inv_cancel,color_one]

private theorem inward_turn (s : Radial.System Q Δ)
    (ho : Interaction.OrthogonalLaw (normalizedLaw Q)) (g : Group3)
    (F : Radial.interior Q 0 R) :
    ∃ hm : pull s ho g F.val ∈ Radial.interior Q 0 R,
      Radial.inward s 0 R ⟨_,hm⟩ = action s ho g (Radial.inward s 0 R F) := by
  have hm : pull s ho g F.val ∈ Radial.interior Q 0 R := by
    apply (chamber_mem s ..).mpr
    refine pull_read (transform_ae s.normalized ho g) (transform_info g ?_)
      ((chamber_mem s ..).mp F.property)
    intro x hx
    simpa only [chamber,Set.mem_ofPred_eq,sub_zero,radius_point] using hx
  refine ⟨hm,?_⟩
  apply (action s ho g).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  apply equal_of_reads s.geometry.conformal
  intro w
  rw [LinearIsometryEquiv.inner_map_eq_flip,LinearIsometryEquiv.symm_symm,action_radial,
    real_inner_smul_right,← Radial.inward_inner,← Radial.inward_inner,← real_inner_smul_right,
    ← pull_reflected s ho]
  exact (pull s ho g).inner_map_map _ _

theorem Tracks.turn_inv (h : Tracks hν S s R i X z) (hS : IsRawField S) (hj : Joint Q)
    (ho : Interaction.OrthogonalLaw (normalizedLaw Q)) (g : Group3) :
    Tracks hν S s R i (fun n => X n ∘ turn g⁻¹) (action s ho g z) := by
  obtain ⟨hm,he⟩ := inward_turn s ho g ⟨_,chart_inside s 0 R hj z⟩
  rw [chart_inward] at he
  refine h.reindex hj (fun _ => turn_law hν g⁻¹) (fun _ => (turn_continuous g).measurable)
    (fun n σ => by rw [turn_mul,mul_inv_cancel,turn_one]) ?_
    (transform_ae s.normalized ho g) (transform_ae s.normalized ho g⁻¹)
    (fun ω => by rw [transform_product,mul_inv_cancel,transform_unit]) (transform_info _ ?_) ?_ hm he
  · intro n U hU σ τ hστ
    refine hU fun x hx => congrArg (StatisticalMechanics.PhaseDiagram.rotatePoint (color g.2))
      (hστ (site g.1⁻¹ x) ?_)
    exact fun hh => hx ((site_box g.1⁻¹ _ x).mpr hh)
  · intro x hx
    simpa only [remote,Set.mem_ofPred_eq,sub_zero,radius_point] using hx
  · intro Ξ _ ρ _ π G q
    refine ⟨fun n => (turn_law hν g⁻¹).comp (q.mesh n),
      (transform_ae s.normalized ho g).comp q.field,q.measurable,fun f => ?_⟩
    simp only [Function.comp_apply,field_turn hS]
    exact q.limit (spatial g.1 (internal g.2 f))

theorem Tracks.mean (h : Tracks hν S s R i X z) (hS : IsRawField S) (hj : Joint Q)
    (ho : Interaction.OrthogonalLaw (normalizedLaw Q)) :
    Tracks hν S s R i (fun n => Spin.mean turn (X n)) (average s ho z) := by
  rw [average_apply]
  have hsum := Tracks.sum fun g => h.turn_inv hS hj ho g
  refine (hsum.scale (tendsto_const_nhds (x := (Fintype.card Group3:ℝ)⁻¹))).congr
    (fun n => turnMean_bounded (h.bounded n)) (.of_forall fun n => ?_)
  funext σ
  refine congrArg ((Fintype.card Group3:ℝ)⁻¹*·) ?_
  exact Fintype.sum_equiv (Equiv.inv Group3) _ _ fun _ => rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
