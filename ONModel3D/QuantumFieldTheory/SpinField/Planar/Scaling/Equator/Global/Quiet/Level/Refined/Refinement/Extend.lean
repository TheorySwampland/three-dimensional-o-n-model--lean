module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Refinement.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Index

/-! Forget the added windows of a finer chart. A union of the
original cells has the same algebra after this substitution.
Extra empty cells can be handled by restricting the primitive to
the indices actually occupied in the chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Refinement


open Set
open Refined.Cell (tile tile_mem border code code_mem pack pack_tiles algebra index Resolves)
open Refined.Parity (Tested)

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]
    {A E : Set ℂ} {D : ι → Set ℂ} {F : κ → Set ℂ} {j : ι → κ} {z : ℂ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H}

def forget (j : ι → κ) (T : Finset κ) := Finset.univ.filter fun i => j i ∈ T

def live (A : Set ℂ) (D : ι → Set ℂ) : Finset (Finset ι) := by
  classical
  exact Finset.univ.filter fun S => (tile A D S).Nonempty

theorem mem_live {T : Finset ι} : T ∈ live A D ↔ (tile A D T).Nonempty := by simp [live]

omit [DecidableEq ι] [Fintype κ] in
theorem mem_forget {i : ι} {T : Finset κ} : i ∈ forget j T ↔ j i ∈ T := by simp [forget]

omit [DecidableEq ι] in
theorem forget_code (hj : ∀ i, F (j i) = D i) (z : ℂ) : forget j (code F z) = code D z := by
  ext i
  simp only [mem_forget,code_mem,hj]

theorem live_algebra (M : Set ℂ → VonNeumannAlgebra H) (A : Set ℂ) (D : ι → Set ℂ) :
    Ignores (live A D) (algebra M A D) := by
  intro S
  refine congrArg M (Set.ext fun z => ?_)
  rw [Cell.mem_pack,Cell.mem_pack]
  exact ⟨fun ⟨i,h,hz⟩ => ⟨i,(Finset.mem_inter.mp h).1,hz⟩,fun ⟨i,h,hz⟩ =>
    ⟨i,Finset.mem_inter.mpr ⟨h,mem_live.mpr ⟨z,hz⟩⟩,hz⟩⟩

structure Extends (M : Set ℂ → VonNeumannAlgebra H) (A : Set ℂ) (D : ι → Set ℂ)
    (F : κ → Set ℂ) (j : ι → κ) : Prop where
  base : Cell.Chart M A D
  fine : Cell.Chart M A F
  windows : ∀ i, F (j i) = D i

namespace Extends

variable (h : Extends M A D F j)
include h

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] in
theorem off (hz : z ∉ border F) : z ∉ border D := by
  intro he
  obtain ⟨i,hi⟩ := mem_iUnion.mp he
  exact hz (mem_iUnion.mpr ⟨j i,by rw [h.windows]; exact hi⟩)

theorem subset (T : Finset κ) : tile A F T ⊆ tile A D (forget j T) := by
  intro z hz
  obtain ⟨ha,hb,hc⟩ := (tile_mem h.fine.opened).mp hz
  exact (tile_mem h.base.opened).mpr ⟨ha,h.off hb,
    (forget_code h.windows z).symm.trans (congrArg (forget j) hc)⟩

theorem agrees : Agrees (algebra M A D) (algebra M A F) (forget j) := by
  intro S
  have hp := Cell.pieces h.base.open_base h.base.bounded h.base.opened
  have ho : IsOpen (pack (tile A D) S) :=
    isOpen_iUnion fun i => isOpen_iUnion fun _ => hp.opened i
  have hi : pack (tile A D) S ⊆ A := fun _ hz => ((pack_tiles h.base.opened).mp hz).1
  refine Cell.recover h.fine.opened h.fine.seams ho (h.base.bounded.subset hi) hi ?_
  intro z hz ht
  rw [pack_tiles h.base.opened,mem_pull,forget_code h.windows]
  exact ⟨fun hv => hv.2.2,fun hv => ⟨hz,h.off ht,hv⟩⟩

theorem resolves (d : Resolves A D E) : Resolves A F E := by
  refine ⟨d.opened,d.inside,fun S => ?_⟩
  exact (d.whole (forget j S)).imp (h.subset S).trans (h.subset S).trans

theorem index_eq (d : Resolves A D E) :
    pull (forget j) (index A D E) ∩ live A F = index A F E ∩ live A F := by
  ext i
  rw [Finset.mem_inter,Finset.mem_inter,mem_pull]
  by_cases hi : i ∈ live A F
  · obtain ⟨z,hz⟩ := mem_live.mp hi
    rw [d.mem (h.subset i hz),(h.resolves d).mem hz]
  simp [hi]

theorem apart {r s : ℝ} (hs : s ≤ r) (i k : Finset κ)
    (hd : Cell.apart (tile A D) r (forget j i) (forget j k)) :
    Cell.apart (tile A F) s i k :=
  ⟨fun he => hd.1 (congrArg _ he),fun _ hz _ hw =>
    hs.trans_lt (hd.2 _ (h.subset i hz) _ (h.subset k hw))⟩

end Extends

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Refinement
