module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.FarMean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Match

/-! Long tuples on a table and its retained subtable. A tuple which
survives the deletion may instead be compared directly by total variation
of the coupled records, retaining cancellation at the outer edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open Posterior

namespace Trim

variable {I J Ω : Type} [Fintype I] [Fintype J] [MeasurableSpace Ω]
    {π : Measure Ω} {T : Ω → Grid.Table I} {U : Ω → Grid.Table J}
    {ν : Grid.Law} {e : J ↪ I} {n : ℕ} {M L E c B : ℝ}

def Split (π : Measure Ω) (T : Ω → Grid.Table I) (ν : Grid.Law) (i : Fin n → I) (E : ℝ) :
    Prop := ∃ k, ∀ b, (∫ ω, distance (T ω) ν i b k ∂π) ≤ E

structure MeanChange (π : Measure Ω) (T : Ω → Grid.Table I) (U : Ω → Grid.Table J)
    (e : J ↪ I) (ν : Grid.Law) (L : ℝ) (n : ℕ) (E : ℝ) : Prop where
  added : ∀ i : Fin n → I, far T L i → (∃ t, i t ∉ Set.range e) → Split π T ν i E
  retained : ∀ j : Fin n → J, far U L j →
    (∀ b, (∫ ω, variation (T ω) (U ω) e ν j b ∂π) ≤ E) ∨
      (Split π T ν (e ∘ j) E ∧ Split π U ν j E)

/-- A budget for an error on a chosen set of parameters. -/
def Charge (π : Measure Ω) (P : Ω → Prop) (X : Ω → ℝ) (E : ℝ) : Prop :=
  ∃ g : Ω → ℝ, Integrable g π ∧ (∫ ω, g ω ∂π) ≤ E ∧
    ∀ ω, 0 ≤ g ω ∧ (P ω → X ω ≤ g ω)

namespace Charge

variable {P : Ω → Prop} {X Y Z : Ω → ℝ} {F : ℝ}

theorem of_empty (h : ¬∃ ω, P ω) (hE : 0 ≤ E) : Charge π P X E :=
  ⟨fun _ => 0,integrable_zero Ω ℝ π,by rw [integral_zero]; exact hE,
    fun ω => ⟨le_rfl,fun hp => (h ⟨ω,hp⟩).elim⟩⟩

theorem mono (h : Charge π P X E) (hs : E ≤ F) : Charge π P X F := by
  obtain ⟨g,hi,hg,hx⟩ := h
  exact ⟨g,hi,hg.trans hs,hx⟩

theorem pair (h : Charge π P X E) (k : Charge π P Y E)
    (hle : ∀ ω, Z ω ≤ X ω + Y ω) : Charge π P Z (2 * E) := by
  obtain ⟨f,hi,hf,hx⟩ := h
  obtain ⟨g,hj,hg,hy⟩ := k
  refine ⟨f + g,hi.add hj,?_,fun ω => ⟨add_nonneg (hx ω).1 (hy ω).1,
    fun hp => (hle ω).trans (add_le_add ((hx ω).2 hp) ((hy ω).2 hp))⟩⟩
  rw [integral_add' hi hj,two_mul]
  exact add_le_add hf hg

theorem collect {P : (Fin n → I) → Ω → Prop}
    {F : (Fin n → I) → (Fin n → Axis) → Ω → ℝ}
    (h : ∀ i b, Charge π (P i) (F i b) E) :
    ∃ g : Ω → ℝ, Integrable g π ∧
      (∫ ω, g ω ∂π) ≤ n.factorial * Chain.tupleCount I n * E ∧
      ∀ ω, 0 ≤ g ω ∧ ∀ i, P i ω → ∀ b, F i b ω ≤ g ω := by
  unfold Charge at h
  choose f hf using h
  let A (ω : Ω) (i : Fin n → I) (b : Fin n → Axis) := f i b ω
  obtain ⟨hi,hb⟩ := totalCost_integral (f := A) (π := π) (g := fun _ _ => E)
    (fun i b => ⟨(hf i b).1,(hf i b).2.1⟩)
  rw [totalCost_const] at hb
  refine ⟨fun ω => n.factorial * totalCost I n (A ω),hi.const_mul _,?_,?_⟩
  · rw [integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  intro ω
  have hx (i b) : 0 ≤ A ω i b := ((hf i b).2.2 ω).1
  have hy (i) : 0 ≤ ∑ b, A ω i b := Finset.sum_nonneg fun b _ => hx i b
  dsimp only
  rw [totalCost,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  refine ⟨Finset.sum_nonneg fun i _ => hy i,?_⟩
  intro i hp b
  exact (((hf i b).2.2 ω).2 hp).trans
    ((Finset.single_le_sum (f := A ω i) (fun b _ => hx i b) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun j => ∑ t, A ω j t) (fun j _ => hy j)
        (Finset.mem_univ i)))

end Charge

end Trim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
