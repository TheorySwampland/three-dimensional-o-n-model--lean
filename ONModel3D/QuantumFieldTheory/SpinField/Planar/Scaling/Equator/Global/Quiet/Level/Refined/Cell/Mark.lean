module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Fine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Form.Region
import Mathlib.Tactic.Ring

/-! Each observed window has a set of marks in the common partition.
Boolean operations on marks give the original window algebras,
including the open parts of the two differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {A B E F : Set ℂ} {z : ℂ} {r : ℝ}
    {ι : Type*}

variable [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ} {i j : ι}

/-- A common family of windows inside a bounded open chart. -/
structure Chart (M : Set ℂ → VonNeumannAlgebra H) (A : Set ℂ) (D : ι → Set ℂ) : Prop where
  net : Seamless M
  open_base : IsOpen A
  bounded : Bornology.IsBounded A
  opened : ∀ i, IsOpen (D i)
  inside : ∀ i, D i ⊆ A
  seams : ∀ i, Seam M (frontier (D i))

def mark (i : ι) : Finset (Finset ι) := Finset.univ.filter fun S => i ∈ S

def algebra (M : Set ℂ → VonNeumannAlgebra H) (A : Set ℂ) (D : ι → Set ℂ)
    (S : Finset (Finset ι)) := M (pack (tile A D) S)

theorem mark_mem {S : Finset ι} : S ∈ mark i ↔ i ∈ S := by simp [mark]

theorem code_mark : code D z ∈ mark i ↔ z ∈ D i := mark_mem.trans code_mem

namespace Chart

variable (c : Chart M A D)

include c

theorem partition : Valuation.Partition (algebra M A D) :=
  (pieces c.open_base c.bounded c.opened).partition c.net

theorem single (i : ι) : algebra M A D (mark i) = M (D i) :=
  (recover c.opened c.seams (c.opened i) (c.bounded.subset (c.inside i))
    (c.inside i) (fun _ _ _ => code_mark.symm)).symm

theorem inter (i j : ι) : algebra M A D (mark i ∩ mark j) = M (D i ∩ D j) := by
  have hi := inter_subset_left (t := D j) |>.trans (c.inside i)
  refine (recover c.opened c.seams ((c.opened i).inter (c.opened j)) (c.bounded.subset hi)
    hi (fun z _ _ => ?_)).symm
  simp only [Finset.mem_inter,code_mark,mem_inter_iff]

theorem union (i j : ι) : algebra M A D (mark i ∪ mark j) = M (D i ∪ D j) := by
  have hi := union_subset (c.inside i) (c.inside j)
  refine (recover c.opened c.seams ((c.opened i).union (c.opened j)) (c.bounded.subset hi)
    hi (fun z _ _ => ?_)).symm
  simp only [Finset.mem_union,code_mark,mem_union]

omit [DecidableEq ι] [Fintype ι] in
theorem outside {z : ℂ} (hz : z ∉ border D) (j : ι) :
    z ∉ D j ↔ z ∉ closure (D j) := by
  refine ⟨fun h h' => hz (mem_iUnion.mpr ⟨j,h',?_⟩),fun h hi => h (subset_closure hi)⟩
  rw [(c.opened j).interior_eq]
  exact h

theorem sdiff (i j : ι) : algebra M A D (mark i \ mark j) = M (D i \ closure (D j)) := by
  have hi : D i \ closure (D j) ⊆ A := sdiff_subset.trans (c.inside i)
  refine (recover c.opened c.seams ((c.opened i).sdiff isClosed_closure) (c.bounded.subset hi)
    hi (fun z _ hz => ?_)).symm
  simp only [Finset.mem_sdiff,code_mark,Set.mem_sdiff,c.outside hz]

end Chart

theorem join_marks (i j : ι) :
    mark i ∩ mark j ∪ (mark j \ mark i) = mark j ∧
    mark i ∩ mark j ∪ (mark i \ mark j) = mark i ∧
    mark i ∩ mark j ∪ (mark j \ mark i) ∪ (mark i \ mark j) = mark i ∪ mark j := by
  refine ⟨?_,?_,?_⟩ <;> ext T <;>
    simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff] <;> tauto

theorem observed_eq (c : Chart M A D) (h : Crossed (D i) (D j)) (x : H) :
    Valuation.observed (algebra M A D) x (mark i ∩ mark j) (mark j \ mark i) (mark i \ mark j) =
      info x M (D i) (D j) := by
  rw [Valuation.observed,(join_marks i j).2.1,c.inter,c.single,c.sdiff,info_left c.net h]

def gap (E F : Set ℂ) (r : ℝ) : Prop :=
  ∀ z ∈ E \ closure F, ∀ w ∈ F \ closure E, r < dist z w

theorem in_piece (c : Chart M A D) {S : Finset ι}
    (hs : S ∈ mark i \ mark j) (hz : z ∈ tile A D S) :
    z ∈ D i \ closure (D j) := by
  obtain ⟨_,hb,rfl⟩ := (tile_mem c.opened).mp hz
  obtain ⟨hi,hj⟩ := Finset.mem_sdiff.mp hs
  exact ⟨code_mark.mp hi,(c.outside hb j).mp (fun h => hj (code_mark.mpr h))⟩

theorem cut (c : Chart M A D) (hd : gap (D i) (D j) r) :
    Valuation.Cut (apart (tile A D) r) (fun _ => True)
      (mark i ∩ mark j) (mark j \ mark i) (mark i \ mark j) := by
  refine ⟨trivial,Finset.disjoint_left.mpr ?_,Finset.disjoint_left.mpr ?_,?_⟩
  · exact fun _ h h' => (Finset.mem_sdiff.mp h').2 (Finset.mem_inter.mp h).1
  · exact fun _ h h' => (Finset.mem_sdiff.mp h').2 (Finset.mem_inter.mp h).2
  intro S hs T ht
  refine ⟨fun he => (Finset.mem_sdiff.mp hs).2 (he.symm ▸ (Finset.mem_sdiff.mp ht).1),?_⟩
  intro z hz w hw
  exact (hd w (in_piece c ht hw) z (in_piece c hs hz)).trans_eq (dist_comm ..)

/-- The same function on unions of atoms recovers every tested pair. -/
theorem primitive [TopologicalSpace.SeparableSpace H] (c : Chart M A D) (hr : 0 < r)
    (hd : Fine (tile A D) r) {x Ω : H} (hx : ‖x‖ = 1) (hΩ : ‖Ω‖ = 1)
    (f : Valuation.Finite (apart (tile A D) r) (fun _ => True) (algebra M A D) x)
    (g : Valuation.Finite (apart (tile A D) r) (fun _ => True) (algebra M A D) Ω) :
    ∃ a : Finset (Finset ι) → ℝ, ∀ i j, Crossed (D i) (D j) → gap (D i) (D j) (3*r) →
      Form.corner M (D i) (D j) x Ω =
        a (mark i) + a (mark j) - a (mark i ∩ mark j) - a (mark i ∪ mark j) := by
  obtain ⟨a,ha⟩ := c.partition.primitive (hd.separation hr) hx hΩ f g
  refine ⟨a,fun i j h hg => ?_⟩
  have he := ha _ _ _ (cut c hg)
  obtain ⟨h₁,h₂,h₃⟩ := join_marks i j
  rw [observed_eq c h,observed_eq c h,Valuation.four,Valuation.four,h₃,h₁,h₂,
    c.inter,c.union,c.single,c.single] at he
  rw [Form.corner,Read.Mix.direction_unit hx,hx,one_pow,one_mul]
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell
