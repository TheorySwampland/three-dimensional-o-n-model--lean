module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Graph.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Moment.Result
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Lattice

/-! The physical readings of the finite marked graph. Use monotonicity
in the free volume for the marked sources, and the exact finite
connection for the unmarked mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Free

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open Bridge (fourPoint freeGraph freeResponse)
open Bridge.Arm (labels relabel relabel_labels relabel_evaluation)
open Bridge.Orientation (four)
open Dipole.Label (Far)

variable {β : ℝ} [IsBoundaryPhase β]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {Λ : Finset Site}

variable (β) in
abbrev graph (Λ : Finset Site) := freeGraph (Threshold.beta_pos (β := β)).le Λ

def location (Λ : Finset Site) : ↥Λ ↪ Site := ⟨Subtype.val,Subtype.val_injective⟩

theorem response_eq (a b : ↥Λ) :
    Graph.coefficient (graph β Λ) (evaluation a / evaluation b) =
      freeResponse (Threshold.beta_pos (β := β)).le Λ a.val b.val := by
  rw [freeResponse,dite_eq_left ⟨a.property,b.property⟩,Bridge.response_one]
  rfl

theorem four_eq (a b c d : ↥Λ) :
    Graph.coefficient (graph β Λ) (four a b c d) =
      fourPoint (freeLaw β Λ) a.val b.val c.val d.val :=
  Bridge.freeGraph_fourPoint Threshold.beta_pos.le Λ a b c d

theorem event_eq (a b c d : ↥Λ) :
    Graph.event (graph β Λ) a b c d = connection β Λ a.val c.val b.val d.val := by
  simp only [Graph.event,connection,response_eq,four_eq]

theorem coefficient_le (hν : IsFreeBoundaryState β ν) (p : XY.Charge ↥Λ) :
    Graph.coefficient (graph β Λ) p ≤ Dipole.corr ν (relabel Subtype.val p) := by
  have h := readings_le_free_cluster Threshold.beta_pos.le le_rfl (Finset.Subset.refl Λ)
    eventually_subset_box (freeState_cluster β) p 1
  rw [readings_charge_one,readings_charge_one,← Bridge.freeGraph_fourier Threshold.beta_pos.le,
    ← Bridge.Arm.readCharge_moment] at h
  rw [free_unique hν Threshold.free_boundary]
  exact h

theorem coefficient_nonneg (p : XY.Charge ↥Λ) : 0 ≤ Graph.coefficient (graph β Λ) p :=
  fourier_nonneg _ (graph β Λ).nonneg _

theorem four_le (hν : IsFreeBoundaryState β ν) (a b c d : ↥Λ) :
    Graph.coefficient (graph β Λ) (four a b c d) ≤
      fourPoint ν a.val b.val c.val d.val := by
  have h := coefficient_le hν (four a b c d)
  simp only [four,map_div,map_mul,relabel_evaluation] at h
  exact h

theorem source_le (hν : IsFreeBoundaryState β ν) (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Λ : Finset Site) (l : ℕ), 1 ≤ l →
      ∀ (X : Fin m → ↥Λ) (a c : ↥Λ), Odd m →
      Pairwise (fun i j => (l:ℝ) ≤ dist (X i).val (X j).val) →
      (∀ i, Far (radius l) (X i).val a.val ∧ Far (radius l) (X i).val c.val) →
      Graph.coefficient (graph β Λ) (Graph.source a c (List.ofFn X)) ≤
        K * Real.sqrt (Dipole.harmonic ν (radius l)) ^ m * Dipole.magnetic ν (radius l) := by
  obtain ⟨K,hK,h⟩ := Dipole.odd_le hν m
  refine ⟨K,hK,fun Λ l hl X a c hm hx he => ?_⟩
  let T := List.ofFn X
  let P := (Trail.sources T).map Subtype.val
  let N := (Trail.sinks T).map Subtype.val
  have hp : (P++N).Perm (List.ofFn (Subtype.val ∘ X)) := by
    simpa only [P,N,T,List.map_append,List.map_ofFn] using
      (Trail.split_perm T).map Subtype.val
  have ho : Odd T.length := by simpa [T]
  have hi : (List.ofFn (Subtype.val ∘ X)).Pairwise (Far (radius l)) := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    exact (Nat.cast_le.mpr (show radius l ≤ l from max_le hl (Nat.div_le_self _ _))).trans
      (hx (ne_of_lt hij))
  have hr := h (radius l) P N a.val c.val
    (by simpa only [List.length_append,List.length_ofFn] using hp.length_eq)
    (by simpa only [P,N,List.length_map] using Trail.split_length ho)
    (hp.symm.pairwise hi Far.symm) (by
      intro x hz
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (hp.mem_iff.mp hz)
      exact he i)
  refine (coefficient_le hν _).trans ?_
  simp only [Graph.source,map_mul,map_pow,map_div,relabel_evaluation,relabel_labels]
  rw [mul_comm (evaluation a.val * evaluation c.val)]
  exact hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Free
end
