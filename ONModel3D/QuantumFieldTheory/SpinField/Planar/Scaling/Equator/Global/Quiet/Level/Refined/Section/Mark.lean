module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Refinement.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Boundary.Window

/-! A name of a subset of the partition is only required to
match on the nonempty pieces. This condition survives intersections
and removal of a closed region, and suffices for all algebra values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Section

open Set Metric
open Refined.Cell (tile code index Resolves pack algebra anchor envelope)
open Refined.Refinement (live mem_live forget lift up)
open Refined.Valuation (Grid Strips)
open Refined.Boundary (band keep Slot Window)

variable {ι κ : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    {V A B E F U : Set ℂ} {z c : ℂ} {D : ι → Set ℂ} {L : κ → Set ℂ}
    {S T X Y : Finset (Finset ι)} {i : Finset ι}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H} {a b r s u : ℝ} {n m : ℕ}

structure Mark (V : Set ℂ) (D : ι → Set ℂ) (S : Finset (Finset ι)) (A : Set ℂ) : Prop where
  resolves : Resolves V D A
  actual : ∀ i ∈ live V D, i ∈ S ↔ i ∈ index V D A

theorem mark (h : Resolves V D A) : Mark V D (index V D A) A := ⟨h,fun _ _ => Iff.rfl⟩

theorem full (hv : IsOpen V) (D : ι → Set ℂ) : Mark V D Finset.univ V := by
  have d : Resolves V D V := ⟨hv,Subset.rfl,fun _ => .inl (fun _ hz => hz.1)⟩
  refine ⟨d,fun i hi => ?_⟩
  obtain ⟨z,hz⟩ := mem_live.mp hi
  exact ⟨fun _ => (d.mem hz).mpr hz.1,fun _ => Finset.mem_univ _⟩

theorem empty (V : Set ℂ) (D : ι → Set ℂ) : Mark V D ∅ ∅ := by
  have d : Resolves V D ∅ := ⟨isOpen_empty,empty_subset _,fun _ => .inr (by simp)⟩
  refine ⟨d,fun i hi => ?_⟩
  obtain ⟨z,hz⟩ := mem_live.mp hi
  rw [d.mem hz]
  exact ⟨fun h => (Finset.notMem_empty i h).elim,fun h => h.elim⟩

namespace Mark

theorem mem (h : Mark V D S A) (hz : z ∈ tile V D i) : i ∈ S ↔ z ∈ A :=
  (h.actual i (mem_live.mpr ⟨z,hz⟩)).trans (h.resolves.mem hz)

theorem inter (h : Mark V D S A) (k : Mark V D T B) : Mark V D (S ∩ T) (A ∩ B) := by
  refine ⟨h.resolves.inter k.resolves,fun i hi => ?_⟩
  obtain ⟨z,hz⟩ := mem_live.mp hi
  rw [Finset.mem_inter,h.mem hz,k.mem hz,(h.resolves.inter k.resolves).mem hz]
  rfl

theorem union (h : Mark V D S A) (k : Mark V D T B) : Mark V D (S ∪ T) (A ∪ B) := by
  refine ⟨h.resolves.union k.resolves,fun i hi => ?_⟩
  obtain ⟨z,hz⟩ := mem_live.mp hi
  rw [Finset.mem_union,h.mem hz,k.mem hz,(h.resolves.union k.resolves).mem hz]
  rfl

theorem off (h : Mark V D S A) (hz : z ∈ tile V D i) :
    i ∉ S ↔ z ∉ closure A := by
  rw [h.actual i (mem_live.mpr ⟨z,hz⟩)]
  exact ⟨fun he => h.resolves.miss he hz,fun he hi => he (subset_closure (h.resolves.piece hi hz))⟩

theorem sdiff (h : Mark V D S A) (k : Mark V D T B) :
    Mark V D (S \ T) (A \ closure B) := by
  refine ⟨h.resolves.sdiff k.resolves,fun i hi => ?_⟩
  obtain ⟨z,hz⟩ := mem_live.mp hi
  rw [Finset.mem_sdiff,h.mem hz,k.off hz,(h.resolves.sdiff k.resolves).mem hz]
  rfl

theorem complement (h : Mark V D S A) (ho : IsOpen V) : Mark V D Sᶜ (V \ closure A) := by
  simpa only [Finset.compl_eq_univ_sdiff] using (full ho D).sdiff h

theorem trim (h : Mark V D S A) : Mark V D (S ∩ live V D) A := by
  refine ⟨h.resolves,fun i hi => ?_⟩
  rw [Finset.mem_inter,and_iff_left hi,h.actual i hi]

theorem eq (h : Mark V D S A) (w : Cell.Chart M V D) : algebra M V D S = M A := by
  rw [← h.resolves.algebra_eq w]
  apply (Refinement.live_algebra M V D).eq
  ext i
  by_cases hi : i ∈ live V D
  · rw [Finset.mem_inter,Finset.mem_inter,h.actual i hi]
  simp [hi]

end Mark

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Section
