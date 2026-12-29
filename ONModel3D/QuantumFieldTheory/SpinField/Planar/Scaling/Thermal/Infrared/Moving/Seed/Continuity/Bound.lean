module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Seed.Continuity.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.Bounds
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.Region.Bound

/-! The same geometric bound holds throughout a compact neighborhood of the incoming sheet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Seed

open Critical Filter QFTInfra.Foundation QFTInfra.CFT Set
open Critical.Interaction hiding radius
open Stress.Geometry
open Stress.Insertion.Radial (inv_continuousAt inv_ne inv_radius)
open Stress.Insertion.Radial.Buffer (mass mass_pos edge)
open Uniqueness.Rank.Radial.Angular
open Uniqueness.Rank.Radial.Angular.Initial (Region Bounds)
open scoped Topology

variable {a : Sheet}

theorem bounded_neighborhood (Δ : ℝ) (R : Region a) (hne : R.site.Nonempty) :
    ∃ T ∈ 𝓝 a.z, IsCompact T ∧
      ∃ hT : ∀ z ∈ T, RegionMove R z, ∃ M, ∀ z (hz : z ∈ T),
        Bounds Δ M (moveRegion R (hT z hz)) := by
  obtain ⟨T, hTn, hTm, hTc⟩ := local_compact_nhds (eventually_region R hne)
  have hT (z) (hz : z ∈ T) : RegionMove R z := hTm hz
  let W := R.left ∪ R.right
  let Z : Set (Point 2) := ⋃ i : Fin a.n, (fun z : Config 2 a.n => z i) '' T
  let A := W ∪ Z
  have hW : IsCompact W := R.compact_left.union R.compact_right
  have hZ : IsCompact Z := isCompact_iUnion fun i => hTc.image (continuous_apply i)
  have hA := hW.union hZ
  have hZm (x) (hx : x ∈ Z) : x ≠ 0 ∧ radius x < 1 ∧ x ∉ W := by
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hx
    exact ⟨(hT z hz).1.2.1 i, (hT z hz).1.2.2 i, (hT z hz).2 i⟩
  have hAm (x) (hx : x ∈ A) : x ≠ 0 ∧ radius x < 1 := by
    rcases hx with hx | hx
    · exact ⟨(region_point R hne hx).1, (region_point R hne hx).2.1⟩
    · exact ⟨(hZm x hx).1, (hZm x hx).2.1⟩
  have hi : ContinuousOn inversion A :=
    fun x hx => (inv_continuousAt (hAm x hx).1).continuousWithinAt
  have hm : ContinuousOn (fun x => (mass Δ x)⁻¹) A := by
    intro x hx
    have h := continuous_radius.continuousAt (x := x)
    exact ((h.rpow_const (p := Δ) (Or.inl (radius_pos (hAm x hx).1).ne')).inv₀
      (mass_pos Δ (hAm x hx).1).ne').continuousWithinAt
  obtain ⟨B, hB⟩ := hA.bddAbove_image hm
  let F : Set Location := ⋃ i : {ij : Fin a.n × Fin a.n // ij.1 ≠ ij.2},
    (fun z : Config 2 a.n => (z i.val.1, z i.val.2)) '' T
  have hF : IsCompact F := isCompact_iUnion fun i =>
    hTc.image ((continuous_apply i.val.1).prodMk (continuous_apply i.val.2))
  let P := ((inversion '' A) ×ˢ A) ∪ R.site ∪ (W ×ˢ Z) ∪ F
  have hP : IsCompact P := ((((hA.image_of_continuousOn hi).prod hA).union R.site_compact).union
    (hW.prod hZ)).union hF
  obtain ⟨C, hC⟩ := Initial.edge_cap Δ hP (by
    rintro ⟨x,y⟩ (((⟨⟨w, hw, rfl⟩, hy⟩ | ⟨hx, hy⟩) | ⟨hx, hy⟩) | hxy)
    · obtain ⟨hn, hr⟩ := hAm w hw
      refine ⟨inv_ne hn, (hAm y hy).1, ?_⟩
      have hs : 1 < radius (inversion w) := by
        rw [inv_radius hn]
        exact (one_lt_inv₀ (radius_pos hn)).mpr hr
      intro he
      change inversion w = y at he
      exact hs.not_ge (by rw [he]; exact (hAm y hy).2.le)
    · exact ⟨(region_point R hne (Or.inl hx)).1, (region_point R hne (Or.inr hy)).1,
        R.separated hx hy⟩
    · refine ⟨(region_point R hne hx).1, (hZm y hy).1, ?_⟩
      intro he
      change x = y at he
      exact (hZm y hy).2.2 (he ▸ hx)
    · obtain ⟨i, z, hz, h⟩ := mem_iUnion.mp hxy
      cases h
      have hz' := (hT z hz).1
      exact ⟨hz'.2.1 i.val.1, hz'.2.1 i.val.2, hz'.1.ne i.property⟩)
  let M := max 1 (max B C)
  have hBM : B ≤ M := (le_max_left ..).trans (le_max_right ..)
  have hCM : C ≤ M := (le_max_right ..).trans (le_max_right ..)
  refine ⟨T, hTn, hTc, hT, M, fun z hz => ?_⟩
  have hZi (i : Fin a.n) : z i ∈ Z := mem_iUnion.mpr ⟨i, z, hz, rfl⟩
  have hsub : (moveRegion R (hT z hz)).all ⊆ A := by
    rintro x (hx | ⟨i, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr (hZi i)
  refine ⟨le_max_left .., ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (div_le_iff₀ (mass_pos Δ (hAm x (hsub hx)).1)).mp (by
      rw [one_div]
      exact (hB (mem_image_of_mem _ (hsub hx))).trans hBM)
  · intro x hx y hy
    exact (hC (inversion x,y) (.inl (.inl (.inl ⟨mem_image_of_mem _ (hsub hx), hsub hy⟩)))).trans hCM
  · intro x hx y hy
    exact (hC (x,y) (.inl (.inl (.inr ⟨hx, hy⟩)))).trans hCM
  · intro x hx i
    exact (hC (x,z i) (.inl (.inr ⟨hx, hZi i⟩))).trans hCM
  · intro i j hij
    exact (hC (z i,z j) (.inr (mem_iUnion.mpr ⟨⟨(i,j), hij⟩, z, hz, rfl⟩))).trans hCM

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Seed
end
