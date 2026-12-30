module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Valuation.Measured

/-! Assign subalgebras to unions of disjoint open pieces. A finite
family of windows determines pieces by all its membership patterns,
after removal of the common seams. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {A B E F : Set ℂ} {z : ℂ} {r : ℝ}
    {ι : Type*}

variable [DecidableEq ι] {D : ι → Set ℂ} {S T : Finset ι}

def pack (D : ι → Set ℂ) (S : Finset ι) := ⋃ i ∈ S, D i

omit [DecidableEq ι] in
theorem mem_pack : z ∈ pack D S ↔ ∃ i ∈ S, z ∈ D i := by simp [pack]

theorem pack_union (D : ι → Set ℂ) (S T : Finset ι) :
    pack D (S ∪ T) = pack D S ∪ pack D T := by
  ext z
  simp only [mem_pack,mem_union,Finset.mem_union]
  constructor
  · rintro ⟨i,h|h,hz⟩
    · exact .inl ⟨_,h,hz⟩
    · exact .inr ⟨_,h,hz⟩
  · rintro (⟨i,h,hz⟩ | ⟨i,h,hz⟩)
    · exact ⟨_,.inl h,hz⟩
    · exact ⟨_,.inr h,hz⟩

structure Pieces (D : ι → Set ℂ) : Prop where
  opened : ∀ i, IsOpen (D i)
  bounded : ∀ i, Bornology.IsBounded (D i)
  separate : ∀ i j, i ≠ j → Disjoint (D i) (D j)

theorem Pieces.partition (p : Pieces D) (w : Seamless M) :
    Valuation.Partition (fun S => M (pack D S)) := by
  have ho (S : Finset ι) : IsOpen (pack D S) :=
    isOpen_iUnion fun i => isOpen_iUnion fun _ => p.opened i
  have hb (S : Finset ι) : Bornology.IsBounded (pack D S) :=
    (Bornology.isBounded_biUnion_finset S).mpr fun i _ => p.bounded i
  refine ⟨fun S => w.planar.matrix _ (ho S) (hb S),?_,?_⟩
  · intro S T h
    refine w.planar.locality (disjoint_left.mpr ?_)
    intro z hz hz'
    obtain ⟨i,hi,hu⟩ := mem_pack.mp hz
    obtain ⟨j,hj,hv⟩ := mem_pack.mp hz'
    have hn : i ≠ j := fun he => Finset.disjoint_left.mp h hi (he.symm ▸ hj)
    exact disjoint_left.mp (p.separate i j hn) hu hv
  · intro S T
    rw [pack_union]
    exact le_antisymm (w.union_le (ho S) (ho T) (hb S) (hb T)) (join_le.mpr
      ⟨w.planar.isotone subset_union_left,w.planar.isotone subset_union_right⟩)

def tile (A : Set ℂ) (D : ι → Set ℂ) (S : Finset ι) : Set ℂ :=
  A ∩ ⋂ i : ι, if i ∈ S then D i else (closure (D i))ᶜ

def border (D : ι → Set ℂ) : Set ℂ := ⋃ i, frontier (D i)

variable [Fintype ι]

def code (D : ι → Set ℂ) (z : ℂ) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => z ∈ D i

omit [DecidableEq ι] in
theorem code_mem {i : ι} : i ∈ code D z ↔ z ∈ D i := by simp [code]

theorem tile_mem (ho : ∀ i, IsOpen (D i)) :
    z ∈ tile A D S ↔ z ∈ A ∧ z ∉ border D ∧ code D z = S := by
  rw [tile,mem_inter_iff,mem_iInter]
  refine and_congr_right fun _ => ⟨fun h => ?_,?_⟩
  · constructor
    · intro he
      obtain ⟨i,hi⟩ := mem_iUnion.mp he
      have hx := h i
      rw [frontier,(ho i).interior_eq] at hi
      split at hx
      · exact hi.2 hx
      · exact hx hi.1
    · ext i
      rw [code_mem]
      have hx := h i
      split at hx
      · next hi => exact iff_of_true hx hi
      · next hi => exact iff_of_false (fun hz => hx (subset_closure hz)) hi
  · rintro ⟨h,rfl⟩ i
    split
    · next hi => exact code_mem.mp hi
    · next hi =>
      intro hz
      exact h (mem_iUnion.mpr ⟨i,hz,fun h' => hi (code_mem.mpr (interior_subset h'))⟩)

theorem pieces (ha : IsOpen A) (hb : Bornology.IsBounded A) (ho : ∀ i, IsOpen (D i)) :
    Pieces (tile A D) where
  opened S := ha.inter (isOpen_iInter_of_finite fun i => by
    split
    · exact ho i
    · exact isClosed_closure.isOpen_compl)
  bounded _ := hb.subset inter_subset_left
  separate _ _ h := disjoint_left.mpr fun _ hx hy =>
    h (((tile_mem ho).mp hx).2.2.symm.trans ((tile_mem ho).mp hy).2.2)

theorem pack_tiles {W : Finset (Finset ι)} (ho : ∀ i, IsOpen (D i)) :
    z ∈ pack (tile A D) W ↔ z ∈ A ∧ z ∉ border D ∧ code D z ∈ W := by
  rw [mem_pack]
  constructor
  · rintro ⟨S,hS,hz⟩
    obtain ⟨ha,hb,rfl⟩ := (tile_mem ho).mp hz
    exact ⟨ha,hb,hS⟩
  · rintro ⟨ha,hb,hz⟩
    exact ⟨_,hz,(tile_mem ho).mpr ⟨ha,hb,rfl⟩⟩

theorem recover (ho : ∀ i, IsOpen (D i)) (hs : ∀ i, Seam M (frontier (D i)))
    (he : IsOpen E) (hb : Bornology.IsBounded E) (hi : E ⊆ A)
    {W : Finset (Finset ι)} (h : ∀ z ∈ A, z ∉ border D → (z ∈ E ↔ code D z ∈ W)) :
    M E = M (pack (tile A D) W) := by
  rw [(Seam.family hs).remove he hb]
  refine congrArg M (Set.ext fun z => ?_)
  rw [pack_tiles ho]
  exact ⟨fun hz => ⟨hi hz.1,hz.2,(h z (hi hz.1) hz.2).mp hz.1⟩,
    fun hz => ⟨(h z hz.1 hz.2.1).mpr hz.2.2,hz.2.1⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell
