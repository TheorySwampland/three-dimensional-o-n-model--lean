module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Known.Shield
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Spin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A shell of tiles around the inner set is a shield when the spins on a
finite union of rectangles are known. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open Finset MeasureTheory StatisticalMechanics NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction (cubeWall)
open Block (width center tile index mem_tile index_mem region mem_region)
open LayerBridge.Surface (inRegion_of_gibbs)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {z x : Site} {J A C : Finset Site} {L k R S : ℕ}

/-- Part of a rectangle in the cube of radius n around o. -/
private def meet (o : Site) (n : ℕ) (e : Site × Site) : Site × Site :=
  (fun i => max (o i - n) (e.1 i),fun i => min (o i + n) (e.2 i))

private theorem mem_meet {o : Site} {n : ℕ} {e : Site × Site} :
    x ∈ Layer.rect (meet o n e) ↔ x ∈ move o (box n) ∧ x ∈ Layer.rect e := by
  rw [Layer.Ramp.mem_rect,Layer.Ramp.mem_rect,mem_cube_iff,← forall_and]
  refine forall_congr' fun i => ?_
  simp only [meet]
  omega

private theorem mem_tile_rect {c : Site} {n : ℕ} :
    x ∈ move c (box n) ↔ x ∈ Layer.rect ((fun i => c i - n,fun i => c i + n) : Site × Site) := by
  rw [mem_cube_iff,Layer.Ramp.mem_rect]

private theorem index_neighbor {n : ℕ} {V : Finset Site} (hk : 1 ≤ k) (hV : ∀ y ∈ V, index z n y ∈ box (k-1))
    (hx : x ∈ neighborhood V) : index z n x ∈ box k := by
  have big {y : Site} (h : index z n y ∈ box (k-1)) : index z n y ∈ box k :=
    Critical.Cut.box_subset (Nat.sub_le _ _) h
  have step {y y' : Site} (h : index z n y ∈ box (k-1)) (hs : ∀ i, |index z n y' i - index z n y i| ≤ 1) :
      index z n y' ∈ box k := by
    rw [mem_box_iff] at h ⊢
    intro i
    have h₁ := h i
    have h₂ := abs_le.mp (hs i)
    omega
  have bond (e : Site × Fin 3) (he : e ∈ incidentBonds V) : index z n e.1 ∈ box k ∧ index z n (target e) ∈ box k := by
    have hs (i : Fin 3) := index_step z n e i
    rcases mem_incident.mp he with h | h
    · exact ⟨big (hV _ h),step (hV _ h) fun i => by have := hs i; rw [abs_le]; omega⟩
    · exact ⟨step (hV _ h) fun i => by have := hs i; rw [abs_le]; omega,big (hV _ h)⟩
  rcases mem_union.mp hx with h | h
  · exact big (hV _ h)
  rcases mem_union.mp h with h | h
  · obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact (bond e he).1
  · obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact (bond e he).2

theorem shell_shield (hν : IsFreeBoundaryState betaChi ν) (hk : 1 ≤ k)
    (hJ : ∃ K : Finset (Site × Site), K.card ≤ 200 ∧ J = K.biUnion Layer.rect)
    (hA : A ⊆ move z (box R)) (hC : Disjoint C (move z (box S))) (hJA : Disjoint J A)
    (h₁ : R + 4 * width L < 3 * width L * k) (h₂ : 3 * width L * k + (3*L+1) ≤ S) :
    ∃ (M : ℕ) (c : ℕ → Site) (U : ℕ → Finset Site), 0 < M ∧ M ≤ (2*k+1)^3 ∧ (∀ j < M, c j ∈ cubeWall k) ∧
      Shield ν J A C L M (fun j => center z L (3 • c j)) U := by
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
  let U (j : ℕ) := tile z ρ (c j) \ J
  have hr (j : ℕ) (x : Site) : x ∈ past J U j ↔ x ∈ J ∨ ∃ i < j, index z ρ x = c i := by
    simp only [past,mem_union,mem_biUnion,mem_range,U,mem_sdiff,mem_tile]
    constructor
    · exact fun h => h.imp_right fun ⟨i,hi,he,_⟩ => ⟨i,hi,he⟩
    · rintro (h | ⟨i,hi,he⟩)
      · exact .inl h
      · by_cases hx : x ∈ J
        · exact .inl hx
        · exact .inr ⟨i,hi,he,hx⟩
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
    have hx' := mem_cube_iff.mp (hA hx) i
    have hb := near x i
    rw [center_apply] at hb
    rcases hi with hi | hi
    · have := big hi
      omega
    · have := big' hi
      omega
  have iC (x : Site) (hx : x ∈ C) : index z ρ x ∉ box k := by
    intro hn
    refine disjoint_left.mp hC hx (mem_cube_iff.mpr fun i => ?_)
    have hv := mem_box_iff.mp hn i
    have hb := near x i
    rw [center_apply] at hb
    have t₁ := mul_le_mul_of_nonneg_left hv.2 (show (0:ℤ) ≤ 3 * width L by omega)
    have t₂ := mul_le_mul_of_nonneg_left hv.1 (show (0:ℤ) ≤ 3 * width L by omega)
    have t₃ : 3 * (width L:ℤ) * -(k:ℤ) = -(3 * width L * k) := by ring
    omega
  have inner_sub : box (k-1) ⊆ box k := Critical.Cut.box_subset (Nat.sub_le _ _)
  let N := region z ρ (box (k-1)) \ J
  have mN (x : Site) : x ∈ N ↔ index z ρ x ∈ box (k-1) ∧ x ∉ J := by rw [mem_sdiff,mem_region]
  have hAN : A ⊆ N := fun x hx => (mN x).mpr ⟨iA x hx,fun h => disjoint_left.mp hJA h hx⟩
  have hPN : Disjoint (past J U M ∪ C) N := by
    refine disjoint_left.mpr fun x hx hn => ?_
    obtain ⟨h₃,h₄⟩ := (mN x).mp hn
    rcases mem_union.mp hx with h | h
    · rcases (hr M x).mp h with h | ⟨i,hi,he⟩
      · exact h₄ h
      · exact (mem_shell.mp (hc i hi)).2 (he ▸ h₃)
    · exact iC x h (inner_sub h₃)
  have hNN : neighborhood N ⊆ past J U M ∪ N := by
    intro x hx
    have h₃ := index_neighbor hk (fun y hy => ((mN y).mp hy).1) hx
    by_cases hj : x ∈ J
    · exact mem_union_left _ ((hr M x).mpr (.inl hj))
    by_cases h₄ : index z ρ x ∈ box (k-1)
    · exact mem_union_right _ ((mN x).mpr ⟨h₄,hj⟩)
    · obtain ⟨j,hj,he⟩ := hs (index z ρ x) (mem_shell.mpr ⟨h₃,h₄⟩)
      exact mem_union_left _ ((hr M x).mpr (.inr ⟨j,hj,he.symm⟩))
  have hg (V : Finset Site) := inRegion_of_gibbs (free_isGibbs hν) V
  refine ⟨M,c,U,?_,?_,hc,?_⟩
  · refine card_pos.mpr ⟨fun _ => (k:ℤ),mem_shell.mpr ⟨?_,fun h => ?_⟩⟩
    · exact mem_box_iff.mpr fun _ => ⟨by omega,le_rfl⟩
    · have := (mem_box_iff.mp h 0).2
      omega
  · exact (card_le_card sdiff_subset).trans_eq (box_card k)
  refine ⟨fun σ => ?_,hPN.mono_right hAN,fun j hj => ?_,fun j _ => ?_,fun j hj => ?_,fun j hj => ?_⟩
  · rw [known_local (hg _) hAN hPN (hNN.trans (union_subset_union subset_union_left (Subset.refl N))),
      known_local (hg _) hAN (hPN.mono_left subset_union_left) hNN]
  · refine disjoint_left.mpr fun x hx hu => ?_
    obtain ⟨h₃,h₄⟩ := mem_sdiff.mp hu
    rcases (hr j x).mp hx with h | ⟨i,hi,he⟩
    · exact h₄ h
    · exact hi.ne (hinj (hi.trans hj) hj (he.symm.trans (mem_tile.mp h₃)))
  · rw [← center_wide]
    exact sdiff_subset
  · obtain ⟨K₀,hK₀,hJ⟩ := hJ
    let o := center z L (3 • c j)
    let V := ((range j).image c).filter fun v => v ∈ move (c j) (box 2)
    let K₂ := V.image fun v => meet o (5 * width L) (fun i => center z ρ v i - ρ,fun i => center z ρ v i + ρ)
    refine ⟨K₀.image (meet o (5 * width L)) ∪ K₂,?_,?_⟩
    · have h₄ : K₂.card ≤ 125 := card_image_le.trans ((card_le_card fun v hv => (mem_filter.mp hv).2).trans_eq
        ((card_map _).trans (box_card 2)))
      have h₃ := card_image_le (s := K₀) (f := meet o (5 * width L))
      exact (card_union_le _ _).trans (by omega)
    · rw [pins_free]
      ext x
      rw [mem_biUnion,mem_inter,hr]
      constructor
      · rintro ⟨hx,h | ⟨i,hi,he⟩⟩
        · rw [hJ] at h
          obtain ⟨e,he,hx'⟩ := mem_biUnion.mp h
          exact ⟨_,mem_union_left _ (mem_image_of_mem _ he),mem_meet.mpr ⟨hx,hx'⟩⟩
        · have hv : c i ∈ move (c j) (box 2) := by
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
          exact ⟨_,mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr
            ⟨mem_image_of_mem c (mem_range.mpr hi),hv⟩)),mem_meet.mpr ⟨hx,mem_tile_rect.mp (mem_tile.mpr he)⟩⟩
      · rintro ⟨r,hr',hx⟩
        rcases mem_union.mp hr' with h | h
        · obtain ⟨e,he,rfl⟩ := mem_image.mp h
          obtain ⟨h₃,h₄⟩ := mem_meet.mp hx
          exact ⟨h₃,.inl (hJ ▸ mem_biUnion.mpr ⟨e,he,h₄⟩)⟩
        · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
          obtain ⟨h₃,h₄⟩ := mem_meet.mp hx
          obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_filter.mp hv).1
          exact ⟨h₃,.inr ⟨i,mem_range.mp hi,mem_tile.mp (mem_tile_rect.mpr h₄)⟩⟩
  · refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨i,hi⟩ := far_coordinate hk (mem_shell.mp (hc j hj)).2
    have q₁ := mem_cube_iff.mp (hA hx) i
    have q₂ := mem_cube_iff.mp hy i
    rw [← center_wide,center_apply] at q₂
    push_cast at q₂
    rcases hi with hi | hi
    · have := big hi
      omega
    · have := big' hi
      omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
