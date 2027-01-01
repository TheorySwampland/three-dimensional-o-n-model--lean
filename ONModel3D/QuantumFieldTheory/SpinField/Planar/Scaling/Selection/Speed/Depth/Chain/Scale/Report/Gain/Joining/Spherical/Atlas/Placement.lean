module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Switch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Frame

/-! Insert a fixed compact testing family into every microscopic cell
of the mesh. Neither the joint law nor the chosen input list changes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open scoped RealInnerProductSpace Topology Classical

open MeasureTheory Reference.Observation
open Letter.Packet.Field.Plane (above mirrorField mirrorTest mirror_apply mirror_twice)
open Planar.Recovery.Strong.Magnetic (info evaluate)
open NonGaussian.Pairing (IntegrableWords)
open Critical QFTInfra.Foundation Stress
open Transformation.Similarity (test test_apply test_compact eq_test)
open Planar.Recovery.Smooth.Exterior.Ball (read factor same_record)
variable {Δ : ℝ} {s : Resolution} {I : Type} [Fintype I] {Q : FieldLaw 2}
open Planar.Recovery.Smooth.Exterior.Ball (values measurable_values)
open UniqueCFT.Kelvin (inv inv_inv inv_eq_zero inv_smooth)
variable {J : Type} {f g h : J → SpinTest 2}

namespace Resolution

variable (s : Resolution) (m : ℕ) (i : Fin (s.count m)) (R : Spacing)

def scaleAt (x : Point 2) :=
  quotient (s.normal m i) (s.localPoint m i R x) * (s.pitch m R).val

theorem scaleAt_pos (x : Point 2) : 0 < s.scaleAt m i R x :=
  mul_pos (quotient_pos ..) (s.pitch m R).property

theorem place (hc : ConformalLaw Q Δ) (hf : ∀ j, HasCompactSupport ⇑(f j))
    (hs : ∀ j, tsupport ⇑(f j) ⊆ probeBall R) :
    ∃ g, Joint Q Δ f g (probeBall R) (s.site m i R) (s.scaleAt m i R) := by
  let a := joint_move hc hf (s.pitch m R) (s.offset m i)
  have he (j : J) : tsupport ⇑(move Δ (s.pitch m R) (s.offset m i) (f j)) ⊆
      openDomain (s.normal m i) north := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := a.support j hy
    exact s.local_safe m i R (hs j hx)
  obtain ⟨u,b⟩ := joint_switch hc (s.normal_unit m i) a.compact he
  let c := joint_move hc b.compact ⟨1,one_pos⟩ origin
  have p := joint_comp a b (fun _ _ => (s.pitch m R).property) (fun _ _ => quotient_pos ..)
  have t := joint_comp p c (fun _ _ => mul_pos (quotient_pos ..) (s.pitch m R).property)
    (fun _ _ => one_pos)
  refine ⟨_,t.restrict ?_ hs ?_ ?_⟩
  · exact fun _ hx => ⟨⟨Set.mem_univ _,s.local_safe m i R hx⟩,Set.mem_univ _⟩
  · intro x _
    simp only [Function.comp_apply,one_smul,site,localPoint]
  intro x _
  simp only [one_mul,scaleAt,localPoint]

theorem place_support {g : J → SpinTest 2}
    (a : Joint Q Δ f g (probeBall R) (s.site m i R) (s.scaleAt m i R))
    (hs : ∀ j, tsupport ⇑(f j) ⊆ probeBall R) (j : J) :
    tsupport ⇑(g j) ⊆ s.cap m i := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := a.support j hy
  exact s.site_cap m i R (hs j hx)

end Resolution

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
