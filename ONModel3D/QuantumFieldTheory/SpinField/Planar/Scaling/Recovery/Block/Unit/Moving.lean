module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Moving.Near

/-! Integer rectangular observations with faces converging in
physical units. Fixed domains sampled at mesh points are included.
Changes to finitely many observations do not affect the estimates. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Unit

open Critical Filter QFTInfra.Foundation
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open scoped Topology

def Moving (D : Set (Point 2)) (a : ℕ → Spacing) (A : ℕ → Set Site) : Prop :=
  ∃ (u v : Point 2) (e : ℕ → Site × Site), (∀ j, u j < v j) ∧
    Tendsto (fun i => location (a i) (e i).1) atTop (𝓝 u) ∧
    Tendsto (fun i => location (a i) (e i).2) atTop (𝓝 v) ∧
    ((D = Placement.inside u v ∧ A =ᶠ[atTop] fun i => ↑(rect (e i))) ∨
     (D = Placement.outside u v ∧ A =ᶠ[atTop] fun i => (↑(rect (e i)) : Set Site)ᶜ))

variable {D E : Set (Point 2)} {a : ℕ → Spacing} {A B A' : ℕ → Set Site} {δ : ℝ}

theorem Rectangular.moving (h : Rectangular D) (ha : Vanishing a) :
    Moving D a (fun i => location (a i) ⁻¹' D) := by
  obtain ⟨u,v,hw,rfl|rfl⟩ := h
  · obtain ⟨e,hu,hv,he⟩ := inside ha u v
    exact ⟨u,v,e,hw,hu,hv,.inl ⟨rfl,.of_forall he⟩⟩
  obtain ⟨e,hu,hv,he⟩ := outside ha u v
  exact ⟨u,v,e,hw,hu,hv,.inr ⟨rfl,.of_forall he⟩⟩

theorem Moving.rectangular (h : Moving D a A) : Rectangular D := by
  obtain ⟨u,v,_,hw,_,_,hh⟩ := h
  exact ⟨u,v,hw,hh.imp And.left And.left⟩

theorem Moving.contains (h : Moving D a A) : Contains D a A := by
  obtain ⟨u,v,e,_,hu,hv,⟨rfl,he⟩|⟨rfl,he⟩⟩ := h
  · intro f hf
    filter_upwards [Placement.inner hu hv f hf,he] with i hi hi'
    exact hi'.symm ▸ hi
  intro f hf
  filter_upwards [Placement.outer hu hv f hf,he] with i hi hi'
  exact hi'.symm ▸ hi

theorem Moving.near (h : Moving D a A) : Near D a A := by
  obtain ⟨u,v,e,hw,hu,hv,⟨rfl,he⟩|⟨rfl,he⟩⟩ := h
  · intro d hd
    filter_upwards [Near.inner hw hu hv d hd,he] with i hi hi'
    exact hi'.symm ▸ hi
  intro d hd
  filter_upwards [Near.outer hu hv d hd,he] with i hi hi'
  exact hi'.symm ▸ hi

theorem Moving.separated (h : Moving D a A) (hB : Near E a B)
    (hd : Disjoint (closure D) (closure E)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop, ∀ x ∈ A i, ∀ y ∈ B i,
      δ ≤ (a i).val * ‖x-y‖ := by
  obtain ⟨d,hp,hg⟩ := h.rectangular.separated hd
  exact ⟨d/2,half_pos hp,h.near.separated hB hp hg⟩

theorem transport_gap (he : A =ᶠ[atTop] A') (hg : Distance.Gap A' B) :
    Distance.Gap A B := by
  obtain ⟨M,n,hn⟩ := hg
  refine ⟨M,n,?_⟩
  filter_upwards [hn,he] with i hi hi'
  exact hi'.symm ▸ hi

theorem Moving.physical (h : Moving D a A) (ha : Vanishing a) (hδ : 0 < δ)
    (hg : ∀ᶠ i in atTop, ∀ x ∈ A i, ∀ y ∈ B i, δ ≤ (a i).val * ‖x-y‖) :
    Distance.Gap A B := by
  obtain ⟨u,v,e,hw,hu,hv,⟨_,he⟩|⟨_,he⟩⟩ := h
  · refine transport_gap he (gap_inner ha hw hu hv hδ ?_)
    filter_upwards [hg,he] with i hi hi'
    exact hi' ▸ hi
  refine transport_gap he (gap_outer ha hw hu hv hδ ?_)
  filter_upwards [hg,he] with i hi hi'
  exact hi' ▸ hi

theorem Moving.gap (h : Moving D a A) (ha : Vanishing a) (hB : Near E a B)
    (hd : Disjoint (closure D) (closure E)) : Distance.Gap A B := by
  obtain ⟨δ,hδ,hg⟩ := h.separated hB hd
  exact h.physical ha hδ hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Unit
