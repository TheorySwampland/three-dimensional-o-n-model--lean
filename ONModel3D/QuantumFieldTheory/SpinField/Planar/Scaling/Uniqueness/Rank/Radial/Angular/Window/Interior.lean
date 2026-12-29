module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Window

/-! Strict radial inequalities and separation persist on a compact
rectangle. The magnetic edge is bounded there for every exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {s : ℝ}

private theorem place_pair {x y : Point 2} (hs : 0 < s) (hs' : s ≤ 1/4) (he : x ≠ y)
    (hx : radius x ∈ Set.Ioo (2*s) (1/2)) (hy : radius y ∈ Set.Ioo (2*s) (1/2)) :
    Place s ![x,y] := by
  have hr (i : Fin 2) : radius (![x,y] i) ∈ Set.Ioo (2*s) (1/2) := by
    fin_cases i
    · exact hx
    exact hy
  refine ⟨⟨Matrix.injective_pair_iff_ne.mpr he,?_,fun i => (hr i).2.trans (by norm_num)⟩,
    hs,hs',fun i => (hr i).1.le,fun i => (hr i).2.le⟩
  intro i hi
  have hp := (mul_pos zero_lt_two hs).trans (hr i).1
  rw [hi] at hp
  simp [radius] at hp

theorem surround {p : Location} (hs : 0 < s) (hs' : s ≤ 1/4) (he : p.1 ≠ p.2)
    (h₁ : 2*s < radius p.1) (h₂ : radius p.1 < 1/2)
    (h₃ : 2*s < radius p.2) (h₄ : radius p.2 < 1/2) :
    ∃ W : Window s, p ∈ interior W.site := by
  have ht : {q : Location | q.1 ≠ q.2} ∈ 𝓝 p :=
    (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds he
  rw [nhds_prod_eq] at ht
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp ht
  let E : Set (Point 2) := radius ⁻¹' Set.Ioo (2*s) (1/2)
  have ho : IsOpen E := isOpen_Ioo.preimage continuous_radius
  have hu : E ∈ 𝓝 p.1 := ho.mem_nhds ⟨h₁,h₂⟩
  have hv : E ∈ 𝓝 p.2 := ho.mem_nhds ⟨h₃,h₄⟩
  obtain ⟨L,hl,hl',hL⟩ := local_compact_nhds (inter_mem hU hu)
  obtain ⟨R,hr,hr',hR⟩ := local_compact_nhds (inter_mem hV hv)
  refine ⟨⟨L,R,hL,hR,?_⟩,mem_interior_iff_mem_nhds.mpr (prod_mem_nhds hl hr)⟩
  intro x hx y hy
  exact place_pair hs hs' (hUV (Set.mk_mem_prod (hl' hx).1 (hr' hy).1)) (hl' hx).2 (hr' hy).2

theorem Window.edge_bound (W : Window s) (Δ : ℝ) :
    ∃ M, 1 ≤ M ∧ ∀ x ∈ W.left, ∀ y ∈ W.right, edge Δ x y ≤ M := by
  have hc : ContinuousOn (fun p : Location => edge Δ p.1 p.2) W.site := by
    intro p hp
    have hg := (W.pair hp).good
    have hx : p.1 ≠ 0 := hg.2.1 0
    have hy : p.2 ≠ 0 := hg.2.1 1
    have he := sub_ne_zero.mpr (W.separated hp.1 hp.2)
    have hl : ContinuousAt (fun q : Location => radius q.1) p :=
      (continuous_radius.comp continuous_fst).continuousAt
    have hr : ContinuousAt (fun q : Location => radius q.2) p :=
      (continuous_radius.comp continuous_snd).continuousAt
    have hd : ContinuousAt (fun q : Location => radius (q.1-q.2)) p :=
      (continuous_radius.comp (continuous_fst.sub continuous_snd)).continuousAt
    exact (((hl.rpow_const (Or.inl (radius_pos hx).ne')).mul
      (hr.rpow_const (Or.inl (radius_pos hy).ne'))).mul
      (hd.rpow_const (Or.inl (radius_pos he).ne'))).continuousWithinAt
  obtain ⟨C,hC⟩ := W.site_compact.bddAbove_image hc
  refine ⟨max 1 C,le_max_left ..,fun x hx y hy => ?_⟩
  exact (hC (Set.mem_image_of_mem _ (Set.mk_mem_prod hx hy))).trans (le_max_right ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
