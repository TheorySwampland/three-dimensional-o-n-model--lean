module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transverse.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Seam

/-! Finite circular boundaries are removable for the chart net.
Filling any omitted seams restores a regular open region without
changing the algebra, so the transverse circle applies there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transverse

open Set Metric
open scoped Topology ComplexConjugate

variable {N S T : Set ℂ} {p q c x y z u v : ℂ} {r s t d ρ ε C : ℝ}

open UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H}
    {ι : Type*}

theorem Circles.seam (h : Circles S) (w : Seamless M) (hc : IsClosed S) :
    Cell.Seam M S := by
  obtain ⟨K,hk,hs⟩ := h
  have he : S ⊆ ⋃ i : K, Metric.sphere i.val.1 i.val.2 := by
    intro z hz
    obtain ⟨i,hi,ht⟩ := mem_iUnion₂.mp (hs hz)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,ht⟩
  exact (Cell.Seam.family (D := fun i : K => Metric.sphere i.val.1 i.val.2)
    (fun i => Cell.circle w i.val.1 (hk _ i.property))).mono w he hc

theorem regularize (w : Seamless M) (ho : IsOpen N) (hb : Bornology.IsBounded N)
    (h : Circles (frontier N)) (c : ℂ) (hd : 0 < d) :
    M (interior (closure N)) = M N ∧ Nonempty (Crossing (interior (closure N)) c d) := by
  refine ⟨?_,crossing (h.mono (frontier_interior_subset.trans frontier_closure_subset))
    interior_closure_idem c hd⟩
  refine le_antisymm ?_ (w.planar.isotone ho.subset_interior_closure)
  rw [(h.seam w isClosed_frontier).remove isOpen_interior (hb.closure.subset interior_subset)]
  exact w.planar.isotone fun _ hz =>
    interior_subset (by_contra fun hn => hz.2 ⟨interior_subset hz.1,hn⟩)

theorem Circles.ball (p : ℂ) (hr : 0 < r) : Circles (frontier (ball p r)) := by
  rw [frontier_ball p hr.ne']
  exact Circles.sphere p hr

theorem Circles.frontier_union (h : Circles (frontier S)) (k : Circles (frontier T)) :
    Circles (frontier (S ∪ T)) :=
  (h.union k).mono ((frontier_union_subset S T).trans
    (union_subset_union inter_subset_left inter_subset_right))

theorem Circles.frontier_inter (h : Circles (frontier S)) (k : Circles (frontier T)) :
    Circles (frontier (S ∩ T)) :=
  (h.union k).mono ((frontier_inter_subset S T).trans
    (union_subset_union inter_subset_left inter_subset_right))

theorem Circles.outside (h : Circles (frontier S)) : Circles (frontier (closure S)ᶜ) := by
  rw [frontier_compl]
  exact h.mono frontier_closure_subset

theorem Circles.frontier_pack {D : ι → Set ℂ}
    (h : ∀ i, Circles (frontier (D i))) (I : Finset ι) :
    Circles (frontier (⋃ i ∈ I, D i)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using Circles.empty
  | insert i I _ ih =>
    rw [show (⋃ j ∈ insert i I, D j) = D i ∪ ⋃ j ∈ I, D j by ext; simp]
    exact (h i).frontier_union ih

theorem Circles.frontier_all [Fintype ι] {D : ι → Set ℂ}
    (h : ∀ i, Circles (frontier (D i))) : Circles (frontier (⋂ i, D i)) := by
  have he : Circles (frontier (⋃ i, (D i)ᶜ)) := by
    have ht := Circles.frontier_pack (D := fun i => (D i)ᶜ)
      (fun i => by rw [frontier_compl]; exact h i) Finset.univ
    simpa using ht
  rwa [← compl_iInter,frontier_compl] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transverse
