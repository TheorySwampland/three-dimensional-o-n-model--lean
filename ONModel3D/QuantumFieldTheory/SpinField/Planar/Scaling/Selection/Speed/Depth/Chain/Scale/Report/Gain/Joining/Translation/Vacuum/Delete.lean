module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Coarse

/-! Suppressing forbidden objects leaves the original scalar extraction intact. Only the centered entries at forbidden labels change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum

open Reference Finset Logarithm
open Real (exp)
open Reference.Gas (difference)
open scoped Classical Topology

variable {I A : Type*} [CommRing A] {G : Gas I} {S D : Finset I}

def suppress (D : Finset I) (V : I → A) (i : I) : A := if i ∈ D then V i else 0

theorem filtered (G : Gas I) (hd : D ⊆ S) :
    G.families D = (G.families S).filter (· ⊆ D) := by
  ext t
  rw [mem_filter,G.mem_families,G.mem_families]
  exact ⟨fun h => ⟨⟨h.1.trans hd,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩

theorem deleted_objects (G : Gas I) (hd : D ⊆ S) (V : I → A) :
    G.partition V D = G.partition (suppress D V) S := by
  rw [Gas.partition,Gas.partition,filtered G hd,sum_filter]
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : t ⊆ D
  · rw [ite_eq_left ht]
    exact prod_congr rfl fun i hi => (ite_eq_left (ht hi)).symm
  obtain ⟨i,hi,hj⟩ := not_subset.mp ht
  rw [ite_eq_right ht]
  exact (prod_eq_zero hi (ite_eq_right hj)).symm

variable [Algebra ℂ A]

theorem unchanged (G : Gas I) (rank : I → ℕ) (a : I → ℂ) (V : I → A)
    {t : Finset (Atom I)} (ht : t.toLeft ⊆ D) :
    part G S (entry G rank a (suppress D V)) t = part G S (entry G rank a V) t := by
  rw [part,part]
  split
  · refine prod_congr rfl ?_
    rintro (i|u) hi
    · rw [entry,entry,suppress,ite_eq_left (ht (mem_toLeft.mpr hi))]
    rfl
  rfl

theorem delete_marked {X : Type*} {U : I → Finset X} {N : X → Finset X} {m rank : I → ℕ}
    {B : ℝ} {a : I → ℂ} (h : Local G S U N m B a) (hr : Set.InjOn rank ↑S)
    (hd : D ⊆ S) (V : I → A) :
    G.partition V D = G.partition a S •
      ∑ t ∈ (atoms G S).powerset, part G S (entry G rank a (suppress D V)) t := by
  rw [deleted_objects G hd,h.factor hr,expansion]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum
end
