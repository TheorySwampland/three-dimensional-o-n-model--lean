module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Cube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A shell of tiles around the inner set is a wall in every lattice box.
The spins known at each step are the outside of the box and earlier tiles
of the shell. Near one tile they fill at most 131 rectangles. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open Finset StatisticalMechanics NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction (cubeWall)
open Block (width center tile index mem_tile index_mem)
open Chain.Scale.Report.Gain.Carrier (cuboid)

variable {a b z x : Site} {A C : Finset Site} {L k R S : ℕ}

/-- The shell with index k as a wall between A and C. -/
theorem shell_wall (hk : 1 ≤ k) (hA : A ⊆ cuboid a b) (hC : C ⊆ cuboid a b) (hA' : A ⊆ move z (box R))
    (hC' : Disjoint C (move z (box S))) (h₁ : R + 4 * width L < 3 * width L * k)
    (h₂ : 3 * width L * k + (3*L+1) ≤ S) :
    ∃ (M : ℕ) (c : ℕ → Site) (U : ℕ → Finset Site), 0 < M ∧ M ≤ (2*k+1)^3 ∧ (∀ j < M, c j ∈ cubeWall k) ∧
      Apart A C ∧ Wall (cuboid a b) A C L M (fun j => center z L (3 • c j)) U := by
  classical
  let T := cubeWall k
  let M := T.card
  let c (j : ℕ) : Site := if h : j < M then (T.equivFin.symm ⟨j,h⟩).val else 0
  have hc (j : ℕ) (hj : j < M) : c j ∈ T := by
    simp only [c,dite_eq_left hj]
    exact (T.equivFin.symm ⟨j,hj⟩).property
  have hs (v : Site) (hv : v ∈ T) : ∃ j < M, c j = v := by
    refine ⟨(T.equivFin ⟨v,hv⟩).val,(T.equivFin ⟨v,hv⟩).isLt,?_⟩
    refine (dite_eq_left (T.equivFin ⟨v,hv⟩).isLt).trans ?_
    rw [Fin.eta,Equiv.symm_apply_apply]
  have hinj {i j : ℕ} (hi : i < M) (hj : j < M) (h : c i = c j) : i = j := by
    simp only [c,dite_eq_left hi,dite_eq_left hj] at h
    exact congrArg Fin.val (T.equivFin.symm.injective (Subtype.ext h))
  let ρ := 3*L+1
  let B := cuboid a b
  let U (j : ℕ) := tile z ρ (c j) ∩ B
  have hr (j : ℕ) (x : Site) : x ∈ rest B U j ↔ x ∈ B ∧ ∀ i < j, index z ρ x ≠ c i := by
    simp only [rest,mem_sdiff,mem_biUnion,mem_range,U,mem_inter,mem_tile]
    constructor
    · exact fun h => ⟨h.1,fun i hi he => h.2 ⟨i,hi,he,h.1⟩⟩
    · exact fun h => ⟨h.1,fun ⟨i,hi,he,_⟩ => h.2 i hi he⟩
  have hw : (0:ℤ) < width L := by exact_mod_cast Block.width_pos L
  have hρ : 2 * (ρ:ℤ) + 1 = 3 * width L := by
    have := wide L
    unfold width at this ⊢
    push_cast
    omega
  have h₁' : (R:ℤ) + 4 * width L < 3 * width L * k := by exact_mod_cast h₁
  have h₂' : 3 * (width L:ℤ) * k + ρ ≤ S := by exact_mod_cast h₂
  have big {t : ℤ} (ht : (k:ℤ) ≤ t) : 3 * (width L:ℤ) * k ≤ 3 * width L * t :=
    mul_le_mul_of_nonneg_left ht (by omega)
  have big' {t : ℤ} (ht : t ≤ -(k:ℤ)) : 3 * (width L:ℤ) * t ≤ -(3 * width L * k) := by
    have := mul_le_mul_of_nonneg_left ht (show (0:ℤ) ≤ 3 * width L by omega)
    linarith only [this]
  have near (x : Site) (i : Fin 3) := mem_cube_iff.mp (index_mem z ρ x) i
  have iA (x : Site) (hx : x ∈ A) : index z ρ x ∈ box (k-1) := by
    by_contra hn
    obtain ⟨i,hi⟩ := far_coordinate hk hn
    have hx' := mem_cube_iff.mp (hA' hx) i
    have hb := near x i
    rw [center_apply] at hb
    rcases hi with hi | hi
    · have := big hi
      omega
    · have := big' hi
      omega
  have iC (x : Site) (hx : x ∈ C) : index z ρ x ∉ box k := by
    intro hn
    refine disjoint_left.mp hC' hx (mem_cube_iff.mpr fun i => ?_)
    have hv := mem_box_iff.mp hn i
    have hb := near x i
    rw [center_apply] at hb
    have t₁ := mul_le_mul_of_nonneg_left hv.2 (show (0:ℤ) ≤ 3 * width L by omega)
    have t₂ := mul_le_mul_of_nonneg_left hv.1 (show (0:ℤ) ≤ 3 * width L by omega)
    have t₃ : 3 * (width L:ℤ) * -(k:ℤ) = -(3 * width L * k) := by ring
    omega
  have inner_sub : box (k-1) ⊆ box k := Critical.Cut.box_subset (Nat.sub_le _ _)
  have hAC : Apart A C := apart_shell hk iA iC
  refine ⟨M,c,U,?_,?_,hc,hAC,?_⟩
  · refine card_pos.mpr ⟨fun _ => (k:ℤ),mem_shell.mpr ⟨?_,fun h => ?_⟩⟩
    · exact mem_box_iff.mpr fun _ => ⟨by omega,le_rfl⟩
    · have := (mem_box_iff.mp h 0).2
      omega
  · refine (card_le_card sdiff_subset).trans_eq ?_
    exact box_card k
  have rA : A ⊆ rest B U M := fun x hx => (hr M x).mpr ⟨hA hx,fun i hi he =>
    (mem_shell.mp (hc i hi)).2 (he ▸ iA x hx)⟩
  have rC : C ⊆ rest B U M := fun x hx => (hr M x).mpr ⟨hC hx,fun i hi he =>
    iC x hx (he ▸ (mem_shell.mp (hc i hi)).1)⟩
  refine ⟨rA,rC,fun σ => ?_,fun j hj x hx => ?_,fun j _ => ?_,fun j hj => ?_,fun j hj => ?_⟩
  · let I := B.filter fun x => index z ρ x ∈ box (k-1)
    let O := B.filter fun x => index z ρ x ∉ box k
    have he : rest B U M = I ∪ O := by
      ext x
      rw [hr,mem_union,mem_filter,mem_filter,← and_or_left]
      refine and_congr_right fun _ => ⟨fun h => ?_,fun h i hi hh => ?_⟩
      · by_contra hn
        push Not at hn
        obtain ⟨j,hj,he⟩ := hs (index z ρ x) (mem_shell.mpr ⟨hn.2,hn.1⟩)
        exact h j hj he.symm
      · obtain ⟨h₃,h₄⟩ := mem_shell.mp (hc i hi)
        rw [hh] at h
        exact h.elim h₄ fun h => h h₃
    rw [he]
    have hd : Disjoint I O := disjoint_filter.mpr fun x _ hx hy => hy (inner_sub hx)
    refine mixed_zero hd
      (apart_shell hk (fun x hx => (mem_filter.mp hx).2) fun x hx => (mem_filter.mp hx).2)
      (fun x hx => mem_filter.mpr ⟨hA hx,iA x hx⟩) (fun x hx => mem_filter.mpr ⟨hC hx,iC x hx⟩) σ
  · obtain ⟨h₃,h₄⟩ := mem_inter.mp hx
    refine (hr j x).mpr ⟨h₄,fun i hi he => ?_⟩
    exact hi.ne (hinj (hi.trans hj) hj (he.symm.trans (mem_tile.mp h₃)))
  · rw [← center_wide]
    exact inter_subset_left
  · let o := center z L (3 • c j)
    let K₁ := (univ : Finset (Fin 3 × Bool)).image (side o (5 * width L) a b)
    let N := ((range j).image c).filter fun v => v ∈ move (c j) (box 2)
    let K₂ := N.image fun v => cell o (5 * width L) a b (center z ρ v) ρ
    refine ⟨K₁ ∪ K₂,?_,?_⟩
    · have h₃ : K₁.card ≤ 6 := card_image_le.trans_eq (by simp)
      have h₄ : K₂.card ≤ 125 := card_image_le.trans ((card_le_card fun v hv => (mem_filter.mp hv).2).trans_eq
        ((card_map _).trans (box_card 2)))
      exact (card_union_le _ _).trans (by omega)
    · ext x
      rw [mem_biUnion,pins,mem_sdiff,hr]
      constructor
      · rintro ⟨hx,hn⟩
        by_cases hB : x ∈ B
        · have hn' : ∃ i < j, index z ρ x = c i := by
            by_contra h
            push Not at h
            exact hn ⟨hB,h⟩
          obtain ⟨i,hi,he⟩ := hn'
          have hv : c i ∈ move (c j) (box 2) := by
            refine mem_cube_iff.mpr fun d => ?_
            have q₁ := mem_cube_iff.mp hx d
            have q₂ := near x d
            rw [center_apply,he] at q₂
            rw [← center_wide,center_apply] at q₁
            push_cast at q₁
            constructor
            · by_contra hh
              have := mul_le_mul_of_nonneg_left (show c i d ≤ c j d - 3 by omega) (show (0:ℤ) ≤ 3 * width L by omega)
              have t : 3 * (width L:ℤ) * (c j d - 3) = 3 * width L * c j d - 9 * width L := by ring
              omega
            · by_contra hh
              have := mul_le_mul_of_nonneg_left (show c j d + 3 ≤ c i d by omega) (show (0:ℤ) ≤ 3 * width L by omega)
              have t : 3 * (width L:ℤ) * (c j d + 3) = 3 * width L * c j d + 9 * width L := by ring
              omega
          refine ⟨_,mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr
            ⟨mem_image_of_mem c (mem_range.mpr hi),hv⟩)),mem_cell.mpr ⟨hx,mem_tile.mpr he,hB⟩⟩
        · obtain ⟨p,hp⟩ := mem_side.mpr ⟨hx,hB⟩
          exact ⟨_,mem_union_left _ (mem_image_of_mem _ (mem_univ p)),hp⟩
      · rintro ⟨r,hr',hx⟩
        rcases mem_union.mp hr' with h | h
        · obtain ⟨p,_,rfl⟩ := mem_image.mp h
          obtain ⟨h₃,h₄⟩ := mem_side.mp ⟨p,hx⟩
          exact ⟨h₃,fun hh => h₄ hh.1⟩
        · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
          obtain ⟨h₃,h₄,h₅⟩ := mem_cell.mp hx
          obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_filter.mp hv).1
          exact ⟨h₃,fun hh => hh.2 i (mem_range.mp hi) (mem_tile.mp h₄)⟩
  · refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨i,hi⟩ := far_coordinate hk (mem_shell.mp (hc j hj)).2
    have q₁ := mem_cube_iff.mp (hA' hx) i
    have q₂ := mem_cube_iff.mp hy i
    rw [← center_wide,center_apply] at q₂
    push_cast at q₂
    rcases hi with hi | hi
    · have := big hi
      omega
    · have := big' hi
      omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
