module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window.Approximate

/-! Finite-dimensional images of smooth window combinations are
closed. Density of point words therefore gives exact representatives
of every projection onto a bounded finite-dimensional band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter MeasureTheory Stress.Geometry
open Insertion.Radial (Space state Good state_smooth inner_state vector)
open scoped Topology ContDiff RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {n : ℕ} {f : Fin n → RealTest}

open Insertion.Radial (dense_lift lin_vector lin_combine combine vector_eq_state Band)

private theorem point_closure (hc : G.IsConformal (fun _ => Δ))
    (w : Insertion.Radial.Word) :
    vector G Δ w ∈ closure (Set.range (Word.vector G Δ)) := by
  rw [vector_eq_state, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨f, hf, ht⟩ := approximate hc w.label w.good hε
  exact ⟨window G Δ w.label f, ⟨⟨w.length, w.label, f, hf⟩, rfl⟩, by rw [dist_comm]; exact ht⟩

theorem image_span (hc : G.IsConformal (fun _ => Δ))
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    (Q : Space G Δ →L[ℝ] H) (x : Space G Δ) :
    Q x ∈ Submodule.span ℝ (Set.range (Q ∘ Word.vector G Δ)) := by
  let V := Submodule.span ℝ (Set.range (Q ∘ Word.vector G Δ))
  have hv : IsClosed {z | Q z ∈ V} := V.isClosed_of_finiteDimensional.preimage Q.continuous
  have he (w : Insertion.Radial.Word) : Q (vector G Δ w) ∈ V := by
    exact closure_minimal (s := Set.range (Word.vector G Δ)) (by
      rintro _ ⟨u, rfl⟩
      exact Submodule.subset_span ⟨u, rfl⟩) hv (point_closure hc w)
  refine (dense_lift G Δ).induction_on (p := fun u => Q u ∈ V) x hv ?_
  intro a
  rw [← lin_vector, lin_combine, combine, map_sum]
  refine V.sum_mem fun i _ => ?_
  rw [map_smul]
  exact V.smul_mem _ (he i.val)

theorem image_exact (hc : G.IsConformal (fun _ => Δ))
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    (Q : Space G Δ →L[ℝ] H) (x : Space G Δ) :
    ∃ N : ℕ, ∃ a : Fin N → Word, ∃ c : Fin N → ℝ,
      Q (∑ i, c i • Word.vector G Δ (a i)) = Q x := by
  obtain ⟨d, hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (image_span hc Q x)
  let e := (Fintype.equivFin d.support).symm
  refine ⟨_, fun i => (e i).val, fun i => d (e i).val, ?_⟩
  rw [Finsupp.sum, ← Finset.sum_attach d.support, ← Finset.univ_eq_attach] at hd
  rw [map_sum]
  simp only [map_smul]
  exact (Equiv.sum_comp e (fun w => d w.val • Q (Word.vector G Δ w.val))).trans hd

theorem representative (hc : G.IsConformal (fun _ => Δ))
    {p : ℝ} (hf : FiniteDimensional ℝ (Band G Δ p)) (x : Space G Δ) :
    ∃ N : ℕ, ∃ a : Fin N → Word, ∃ c : Fin N → ℝ,
      (∑ i, c i • Word.vector G Δ (a i)) - x ∈ (Band G Δ p)ᗮ := by
  let : CompleteSpace (Band G Δ p) := FiniteDimensional.completeSpace ℝ _
  obtain ⟨N, a, c, he⟩ := image_exact hc (Band G Δ p).orthogonalProjectionOnto x
  exact ⟨N, a, c, (Band G Δ p).orthogonalProjectionOnto_eq_zero_iff.mp
    (by rw [map_sub, he, sub_self])⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
