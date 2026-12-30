module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Gram
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Sector

/-! Clipped readings may be constructed using different rectangles.
On the heat-generated subspace their actions agree exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift

open Critical MeasureTheory
open Equator.Rigid.Special.Axis
open Selection.Letter.Packet.Field.Annulus (move move_add move_zero moveEquiv)
open scoped InnerProductSpace ComplexConjugate

variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : Probe.Traces hm} {C : ℂ → H →L[ℂ] H} {Ω : H} {B : Cut → H →L[ℂ] H}

open Critical.Rotation (Plane)
open Equator.Loop.Time.Light.Plane (rectangle)

theorem covers (b : Probe.Letter) :
    ∃ d e : ℂ, Transfer.planeComplex '' tsupport b.plane ⊆ rectangle d e := by
  have h (i : Fin 2) := b.plane_compact.isCompact.image
    (show Continuous (fun x : Plane => x i) by fun_prop)
  obtain ⟨d,hd⟩ := (h 0).bddBelow
  obtain ⟨e,he⟩ := (h 1).bddBelow
  obtain ⟨u,hu⟩ := (h 0).bddAbove
  obtain ⟨v,hv⟩ := (h 1).bddAbove
  refine ⟨⟨d,e⟩,⟨u,v⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have hm (i : Fin 2) : x i ∈ (fun y : Plane => y i) '' tsupport b.plane :=
    Set.mem_image_of_mem _ hx
  exact ⟨⟨hd (hm 0),he (hm 1)⟩,hu (hm 0),hv (hm 1)⟩

def cut (b : Probe.Letter) {c : ℝ} (hc : 0 < c) : Cut :=
  ⟨b,c,hc,(covers b).choose,(covers b).choose_spec.choose,(covers b).choose_spec.choose_spec⟩

private theorem same_reading (T : Probe.Traces hm) {b b' : Cut}
    (hb : b.letter = b'.letter) (hc : b.c = b'.c) (s : ℝ) (l : Steps) :
    observe T ((s,b)::l) 0 = observe T ((s,b')::l) 0 := by
  obtain ⟨a,c,hc₁,d,e,h⟩ := b
  obtain ⟨a',c',hc₂,d',e',h'⟩ := b'
  change a = a' at hb
  change c = c' at hc
  subst a' c'
  funext w
  rw [observe,observe]

variable {S : LatticeFamily} (hS : IsRawField S) (hQ : Q ∈ family S)
    (h : Wick T C Ω B) {b b' : Cut} (hb : b.letter = b'.letter) (hc : b.c = b'.c)

include hS hQ h hb hc

private theorem same_heat {s : ℝ} (hs : 0 < s) {l : Steps} (hl : Positive l) :
    act C B ((s,b)::l) Ω = act C B ((s,b')::l) Ω := by
  have he (r : Steps) (hr : Positive r) :
      ⟪act C B r Ω,act C B ((s,b)::l) Ω⟫_ℂ =
        ⟪act C B r Ω,act C B ((s,b')::l) Ω⟫_ℂ := by
    rw [Wick.pair hS hQ h hr (present h.clock T B ((positive_cons (b := b)).mpr ⟨hs,hl⟩)),
      Wick.pair hS hQ h hr (present h.clock T B ((positive_cons (b := b')).mpr ⟨hs,hl⟩)),
      same_reading T hb hc s l]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right,he _ ((positive_cons (b := b)).mpr ⟨hs,hl⟩),
    he _ ((positive_cons (b := b')).mpr ⟨hs,hl⟩),sub_self,sub_self,sub_self]

theorem Wick.sharp_eq : sharp C Ω B b = sharp C Ω B b' := by
  let F := B b - B b'
  have hspan : Submodule.span ℂ (seeds C Ω B) ≤ LinearMap.ker F.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l,hl,rfl⟩
    have hzero (s : ℝ) (hs : 0 < s) :
        C ((s:ℂ)*Complex.I) (F (act C B l Ω)) ∈ (⊥ : Submodule ℂ H) := by
      unfold F
      rw [Submodule.mem_bot,_root_.sub_apply,map_sub,sub_eq_zero]
      exact same_heat hS hQ h hb hc hs hl
    have hz : IsClosed ((⊥ : Submodule ℂ H) : Set H) := by
      change IsClosed ({0} : Set H)
      exact isClosed_singleton
    have hx := orbit_mem h.clock _ hz _ hzero (show 0 ≤ (0:ℂ).im by simp)
    rw [h.clock.zero,one_apply_eq_self,Submodule.mem_bot] at hx
    exact hx
  have hker := Submodule.topologicalClosure_minimal _ hspan F.isClosed_ker
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  rw [h.sharp_val,h.sharp_val]
  exact sub_eq_zero.mp (hker x.property)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift
end
