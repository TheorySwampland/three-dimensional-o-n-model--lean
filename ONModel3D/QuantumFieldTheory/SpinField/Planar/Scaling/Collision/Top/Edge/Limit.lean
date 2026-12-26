module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top.Edge.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top.Edge.Positive
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Linear

/-! From lattice windows to the designated-edge inequality in the field
law. Both directions retain the same sum over alternative partners.
All positive and negative windows can overlap. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical NonGaussian Filter
open Removal (mark mark_cons mark_map sample sample_positive sample_all sample_value)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
  {a b : RealTest} {p n : List RealTest}

private theorem law_reverse (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : UnitFn) (d : Spacing) (ha : Window a) (hb : Window b) (hp : Windows p) (hn : Windows n) :
    let M := moment (law ν S z d)
    (M [a] [b]).re * (M p n).re ≤ (M (a::p) (b::n)).re +
      mark (fun t m => (M [t] [b]).re * (M (a::m) n).re) p := by
  have h := Removal.reverse_bound hν (sample_positive hS z d ha) (sample_positive hS z d hb)
    (sample_all hS z d hp) (sample_all hS z d hn)
  rw [Removal.Reverse,← List.map_cons,← List.map_cons,mark_map,sample_value,sample_value] at h
  have hpair (u v : RealTest) :
      Removal.value ν [sample hS z d u] [sample hS z d v] = moment (law ν S z d) [u] [v] :=
    sample_value ν hS z d [u] [v]
  simp only [hpair,← List.map_cons,sample_value] at h
  exact h

theorem law_edge (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : UnitFn) (d : Spacing) (ha : Window a) (hb : Window b) (hp : Windows p) (hn : Windows n) :
    Top.Edge (moment (law ν S z d)) a b p n := by
  let μ := law ν S z d
  have hap : Windows (a::p) := List.forall_mem_cons.mpr ⟨ha,hp⟩
  have h : (moment μ (b::n) (a::p)).re ≤
      mark (fun t m => (moment μ [b] [t]).re * (moment μ n m).re) (a::p) :=
    law_moment_remove hν hS z d hb hn hap
  rw [mark_cons,moment_re_comm μ (b::n),moment_re_comm μ [b] [a],moment_re_comm μ n p] at h
  refine abs_le.mpr ⟨?_,?_⟩
  · have hr := law_reverse hν hS z d ha hb hp hn
    dsimp only at hr
    linarith only [hr]
  · refine sub_le_iff_le_add'.mpr (h.trans_eq ?_)
    apply congrArg ((moment μ [a] [b]).re * (moment μ p n).re + ·)
    exact Finset.sum_congr rfl fun i _ => by
      dsimp only
      rw [moment_re_comm μ [b],moment_re_comm μ n]

theorem Input.edge (h : Input ν S z μ Δ)
    (ha : Window a) (hb : Window b) (hp : Windows p) (hn : Windows n) :
    Top.Edge (moment μ) a b p n :=
  Top.Edge.of_tendsto (L := atBot) (A := fun d => moment (law ν S z d))
    (Eventually.of_forall fun d => law_edge h.free h.raw z d ha hb hp hn)
    (fun p n => tendsto_moment h.limit p n)

/-- Separate deterministic units on the two signs, including zero units
on unused labels. -/
theorem Input.edge_labels (h : Input ν S z μ Δ) {I : Type} (f : I → RealTest)
    (hf : ∀ i, Window (f i)) (r s : I → ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (a b : I) (p n : List I) :
    Top.Edge (Stable.scaled (fun p n => moment μ (p.map f) (n.map f)) r s) a b p n := by
  have hw (m : List I) : Windows (m.map f) := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    exact hf i
  exact (Top.Edge.pull f (h.edge (hf a) (hf b) (hw p) (hw n))).scale r s hr hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
