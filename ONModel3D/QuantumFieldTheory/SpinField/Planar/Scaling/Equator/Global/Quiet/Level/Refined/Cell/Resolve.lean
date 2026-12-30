module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Mark

/-! A region resolved by the partition is a union of whole pieces
up to the common seams. Index only nonempty pieces, so that
intersections, open differences and unions on the list agree with
their actual geometric constructions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {A B E F : Set ℂ} {z : ℂ} {r : ℝ}
    {ι : Type*}

variable [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ} {T : Finset ι}

structure Resolves (A : Set ℂ) (D : ι → Set ℂ) (E : Set ℂ) : Prop where
  opened : IsOpen E
  inside : E ⊆ A
  whole : ∀ S, tile A D S ⊆ E ∨ tile A D S ⊆ (closure E)ᶜ

def index (A : Set ℂ) (D : ι → Set ℂ) (E : Set ℂ) : Finset (Finset ι) := by
  classical
  exact Finset.univ.filter fun S => (tile A D S ∩ E).Nonempty

theorem mem_index : T ∈ index A D E ↔ (tile A D T ∩ E).Nonempty := by
  simp [index]

omit [Fintype ι] in
theorem Chart.resolves (c : Chart M A D) (i : ι) : Resolves A D (D i) := by
  refine ⟨c.opened i,c.inside i,fun S => ?_⟩
  by_cases hi : i ∈ S
  · left
    intro z hz
    simpa only [ite_eq_left hi] using (mem_iInter.mp hz.2 i)
  right
  intro z hz
  simpa only [ite_eq_right hi] using (mem_iInter.mp hz.2 i)

namespace Resolves

variable (d : Resolves A D E) (e : Resolves A D F)

omit [Fintype ι] in
theorem union (d : Resolves A D E) (e : Resolves A D F) : Resolves A D (E ∪ F) := by
  refine ⟨d.opened.union e.opened,union_subset d.inside e.inside,fun S => ?_⟩
  rcases d.whole S with h|h
  · exact .inl (h.trans subset_union_left)
  rcases e.whole S with k|k
  · exact .inl (k.trans subset_union_right)
  rw [closure_union,compl_union]
  exact .inr (subset_inter h k)

omit [Fintype ι] in
theorem inter (d : Resolves A D E) (e : Resolves A D F) : Resolves A D (E ∩ F) := by
  refine ⟨d.opened.inter e.opened,inter_subset_left.trans d.inside,fun S => ?_⟩
  rcases d.whole S with h|h
  · rcases e.whole S with k|k
    · exact .inl (subset_inter h k)
    exact .inr (k.trans (compl_subset_compl.mpr (closure_mono inter_subset_right)))
  exact .inr (h.trans (compl_subset_compl.mpr (closure_mono inter_subset_left)))

omit [Fintype ι] in
theorem sdiff (d : Resolves A D E) (e : Resolves A D F) : Resolves A D (E \ closure F) := by
  refine ⟨d.opened.sdiff isClosed_closure,sdiff_subset.trans d.inside,fun S => ?_⟩
  rcases d.whole S with h|h
  · rcases e.whole S with k|k
    · have hs : closure (E \ closure F) ⊆ Fᶜ :=
        closure_minimal (fun _ hz hi => hz.2 (subset_closure hi)) e.opened.isClosed_compl
      exact .inr (fun _ hz he => hs he (k hz))
    exact .inl (fun _ hz => ⟨h hz,k hz⟩)
  exact .inr (h.trans (compl_subset_compl.mpr (closure_mono sdiff_subset)))

include d

theorem piece (h : T ∈ index A D E) : tile A D T ⊆ E := by
  rcases d.whole T with he|he
  · exact he
  obtain ⟨_,hz,h'⟩ := mem_index.mp h
  exact (he hz (subset_closure h')).elim

theorem mem (hz : z ∈ tile A D T) : T ∈ index A D E ↔ z ∈ E :=
  ⟨fun h => d.piece h hz,fun h => mem_index.mpr ⟨_,hz,h⟩⟩

theorem miss (h : T ∉ index A D E) : tile A D T ⊆ (closure E)ᶜ := by
  rcases d.whole T with he|he
  · exact fun _ hz => (h ((d.mem hz).mpr (he hz))).elim
  exact he

theorem code_iff (ho : ∀ i, IsOpen (D i)) (ha : z ∈ A) (hz : z ∉ border D) :
    code D z ∈ index A D E ↔ z ∈ E :=
  d.mem ((tile_mem ho).mpr ⟨ha,hz,rfl⟩)

theorem algebra_eq (c : Chart M A D) : algebra M A D (index A D E) = M E :=
  (recover c.opened c.seams d.opened (c.bounded.subset d.inside) d.inside
    (fun _ ha hz => (d.code_iff c.opened ha hz).symm)).symm

theorem algebra_compl (c : Chart M A D) :
    algebra M A D (index A D E)ᶜ = M (A \ closure E) := by
  refine (recover c.opened c.seams (c.open_base.sdiff isClosed_closure)
    (c.bounded.subset sdiff_subset) sdiff_subset (fun z ha hz => ?_)).symm
  have ht := (tile_mem (A := A) (S := code D z) c.opened).mpr ⟨ha,hz,rfl⟩
  rw [Finset.mem_compl]
  exact ⟨fun h he => h.2 (subset_closure (d.piece he ht)),fun he => ⟨ha,d.miss he ht⟩⟩

end Resolves

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell
