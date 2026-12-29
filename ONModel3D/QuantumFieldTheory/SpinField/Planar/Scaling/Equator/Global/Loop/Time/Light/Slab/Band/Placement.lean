module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Word.Cell

/-! # Placing two bounded bands in a common reflected cell -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit block mem_block)
open Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)
open Word (incidentSites)
open scoped Topology Matrix.Norms.L2Operator


open Angular (edgeNeighbourhood edgeStep edgeStarts mem_edgeStarts)

variable {s t : Finset Bit} {j : Fin 2} {L R B : ℕ} {a : Sweep.Site}

/-- A translated pair of supports with a central empty coordinate strip.
The nearest-neighbor bonds are included in both geometric tests. -/
structure Placement (j : Fin 2) (L R : ℕ) (a : Sweep.Site) (s t : Finset Bit) : Prop where
  near : ∀ z ∈ incidentSites s ∪ incidentSites t, ∀ i : Fin 2,
    8 * |z i + a i - (if i = j then 2*(L:ℤ) else L)| ≤ L
  left : ∀ z ∈ incidentSites s, z j + a j ≤ 2*(L:ℤ) - 4*R
  right : ∀ z ∈ incidentSites t, 2*(L:ℤ) + 4*R ≤ z j + a j

theorem Placement.disjoint (h : Placement j L R a s t) (hR : 0 < R) :
    Disjoint (incidentSites s) (incidentSites t) := by
  refine Finset.disjoint_left.mpr fun z hz hz' => ?_
  have hl := h.left z hz
  have hr := h.right z hz'
  omega

theorem Placement.inside (h : Placement j L R a s t) (hL : 0 < L)
    {u : Finset Bit} (hu : incidentSites u ⊆ incidentSites s ∪ incidentSites t) :
    Word.InCell (4*L-1) (4*L-1) a u := by
  intro z hz
  have hstep (i : Fin 2) : 0 ≤ z i + a i ∧ z i + a i ≤ ((4*L-1:ℕ):ℤ) := by
    have h₁ := h.near z (hu hz) i
    rw [abs_eq_max_neg] at h₁
    split at h₁ <;> omega
  exact ⟨(hstep 0).1,(hstep 0).2,hstep 1⟩

theorem incident_close {A : Finset Sweep.Site} {z : Sweep.Site}
    (hz : z ∈ edgeNeighbourhood A) :
    ∃ x ∈ A, ∀ i : Fin 2, |z i - x i| ≤ 1 := by
  have hd (d i : Fin 2) : |edgeStep d i| ≤ 1 := by
    simp only [edgeStep,Pi.single_apply]
    split <;> decide
  obtain ⟨d,_,hz⟩ := Finset.mem_biUnion.mp hz
  rcases Finset.mem_union.mp hz with h | h
  · rcases mem_edgeStarts.mp h with h' | h'
    · exact ⟨z,h',by simp⟩
    refine ⟨z + edgeStep d,h',fun i => ?_⟩
    rw [Pi.add_apply]
    have := abs_le.mp (hd d i)
    rw [abs_le]
    omega
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
  rcases mem_edgeStarts.mp hx with h' | h'
  · refine ⟨x,h',fun i => ?_⟩
    rw [Pi.add_apply]
    have := abs_le.mp (hd d i)
    rw [abs_le]
    omega
  exact ⟨_,h',by simp⟩

theorem block_close {A : Finset Sweep.Site} {d : ℕ} {z : Sweep.Site}
    (hz : z ∈ incidentSites (block d A)) :
    ∃ x ∈ A, ∀ i : Fin 2, |z i - x i| ≤ 1 := by
  obtain ⟨x,hx,he⟩ := incident_close hz
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨_,(mem_block.mp hy).1,he⟩

private theorem cut (j : Fin 2) (S T : Finset Sweep.Site)
    (hs : ∀ z ∈ S, |z j| ≤ B) (ht : ∀ z ∈ T, |z j| ≤ B)
    (hg : ∀ x ∈ S, ∀ y ∈ T, 8*(R:ℤ) ≤ y j - x j) :
    ∃ c : ℤ, |c| ≤ (B:ℤ) + 4*R ∧
      (∀ x ∈ S, x j ≤ c - 4*R) ∧ (∀ y ∈ T, c + 4*R ≤ y j) := by
  let D := insert (-(B:ℤ) - 4*R) (S.image (fun x => x j + 4*(R:ℤ)))
  have hd : -(B:ℤ) - 4*R ∈ D := Finset.mem_insert_self _ _
  have hD : D.Nonempty := ⟨_,hd⟩
  refine ⟨D.max' hD,abs_le.mpr ⟨?_,?_⟩,?_,?_⟩
  · have := D.le_max' _ hd
    omega
  · refine D.max'_le hD _ fun z hz => ?_
    rcases Finset.mem_insert.mp hz with rfl | hz
    · omega
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    have := abs_le.mp (hs x hx)
    omega
  · intro x hx
    have := D.le_max' (x j + 4*(R:ℤ)) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))
    omega
  · intro y hy
    have h : D.max' hD ≤ y j - 4*R := by
      refine D.max'_le hD _ fun z hz => ?_
      rcases Finset.mem_insert.mp hz with rfl | hz
      · have := abs_le.mp (ht y hy)
        omega
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      have := hg x hx y hy
      omega
    omega

/-- The center is chosen even when one or both supports are empty. -/
theorem exists_placement (j : Fin 2)
    (hs : ∀ z ∈ incidentSites s, ∀ i : Fin 2, |z i| ≤ B)
    (ht : ∀ z ∈ incidentSites t, ∀ i : Fin 2, |z i| ≤ B)
    (hg : ∀ x ∈ incidentSites s, ∀ y ∈ incidentSites t, 8*(R:ℤ) ≤ y j - x j)
    (hL : 8*(2*B + 4*R) ≤ L) :
    ∃ a, Placement j L R a s t := by
  obtain ⟨c,hc,h₁,h₂⟩ := cut j _ _ (fun z hz => hs z hz j) (fun z hz => ht z hz j) hg
  refine ⟨(fun i => if i = j then 2*(L:ℤ) - c else L),?_,?_,?_⟩
  · intro z hz i
    have hz' : |z i| ≤ B := by
      rcases Finset.mem_union.mp hz with hz | hz
      · exact hs z hz i
      · exact ht z hz i
    have hbound := abs_le.mp hz'
    have hcut := abs_le.mp hc
    rw [abs_eq_max_neg]
    split <;> omega
  · intro z hz
    have := h₁ z hz
    simp only [ite_true]
    omega
  · intro z hz
    have := h₂ z hz
    simp only [ite_true]
    omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band
end
