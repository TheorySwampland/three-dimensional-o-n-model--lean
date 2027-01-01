module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup.Piece

/-! Distribute the vacancy sum over any finite partition with mutually disjoint realized parent supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup

open Finset Acceleration Turn
open Register (Geometry Packet lattice contact_iff)
open Draw (Marked Mark output Choice markedPackets mem_markedPackets Agrees Includes Available
  attached splits mem_splits fuse exteriorSet combined ensemble outside)
open Translation.Packet (packets packets_eq mem_packets)
open Translation.Vacuum (blocks distant)
open Stress.Fixed.Construction.Mesh.Root
open Precision.Count (Connected)
open Lift (marker)
open scoped Classical

variable {H r u δ : ℝ} {m : ℕ} {M A U B X Y : Finset Site}
    {S D P T V W : Finset (Finset Site)} {p q : Marked}

variable {I : Type} [Fintype I] {b : I → Marked}

structure Group (m : ℕ) (p : Marked) (b : I → Marked) : Prop where
  agrees : ∀ i, Agrees (b i) p
  cover : ∀ X ∈ p.1, ∃ i, X ∈ (b i).1
  distinct : ∀ i j, i ≠ j → Disjoint (b i).1 (b j).1
  separate : ∀ i j, i ≠ j → Disjoint (output m (b i).2) (output m (b j).2)

abbrev Parts (m : ℕ) (A : Finset Site) (b : I → Marked) :=
  ∀ i, ↥(options m A (b i))

def collect (v : Parts m A b) := univ.biUnion fun i => (v i).val

theorem mem_collect {v : Parts m A b} :
    X ∈ collect v ↔ ∃ i, X ∈ (v i).val := by
  simp only [collect,mem_biUnion,mem_univ,true_and]

omit [Fintype I] in
theorem valid (v : Parts m A b) (i : I) : Vacancy m A (b i).2 (v i).val :=
  mem_options.mp (v i).property

namespace Group

variable (hg : Group m p b)
include hg

theorem select (v : Parts m A b) (i : I) :
    collect v ∩ (b i).1 = (v i).val := by
  ext X
  rw [mem_inter,mem_collect]
  constructor
  · rintro ⟨⟨j,hj⟩,hi⟩
    by_cases e : i = j
    · rwa [e]
    exact (disjoint_left.mp (hg.distinct i j e) hi ((valid v j).1 hj)).elim
  exact fun hi => ⟨⟨i,hi⟩,(valid v i).1 hi⟩

theorem combine (v : Parts m A b) : Vacancy m A p.2 (collect v) := by
  refine vacancy_iff.mpr ⟨?_,?_⟩
  · intro X hX
    obtain ⟨i,hi⟩ := mem_collect.mp hX
    exact (hg.agrees i).1 ((valid v i).1 hi)
  intro X hX hx
  obtain ⟨i,hi⟩ := hg.cover X hX
  obtain ⟨ha,hd⟩ := (vacancy_iff.mp (valid v i)).2 X hi
    (fun h => hx (mem_collect.mpr ⟨i,h⟩))
  refine ⟨ha,fun Z hZ => ?_⟩
  obtain ⟨j,hj⟩ := mem_collect.mp hZ
  have hz := (valid v j).1 hj
  rw [← (hg.agrees i).title_eq hi,← (hg.agrees j).title_eq hz]
  by_cases e : i = j
  · subst j
    exact hd Z hj
  exact Disjoint.mono (Draw.subset_output m _ hi) (Draw.subset_output m _ hz)
    (hg.separate i j e)

def equiv (A : Finset Site) (hg : Group m p b) :
    Parts m A b ≃ ↥(options m A p) where
  toFun v := ⟨collect v,mem_options.mpr (hg.combine v)⟩
  invFun V i :=
    ⟨V.val ∩ (b i).1,mem_options.mpr (restrict (mem_options.mp V.property) (hg.agrees i))⟩
  left_inv v := funext fun i => Subtype.ext (hg.select v i)
  right_inv V := by
    apply Subtype.ext
    ext X
    rw [mem_collect]
    constructor
    · rintro ⟨i,hi⟩
      exact (mem_inter.mp hi).1
    intro hx
    obtain ⟨i,hi⟩ := hg.cover X ((mem_options.mp V.property).1 hx)
    exact ⟨i,mem_inter.mpr ⟨hx,hi⟩⟩

theorem sum [DecidableEq I] {G : Type*} [AddCommMonoid G] (A : Finset Site)
    (f : Finset (Finset Site) → G) :
    ∑ V ∈ options m A p, f V = ∑ v : Parts m A b, f (collect v) := by
  rw [← sum_attach]
  exact (Fintype.sum_equiv (equiv A hg) _ _ fun _ => rfl).symm

end Group

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup
end
