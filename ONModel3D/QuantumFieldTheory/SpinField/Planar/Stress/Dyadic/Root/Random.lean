module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.LongBound

/-! Compare short posterior records before summing over tuples. This
allows each tuple to use its own estimate averaged over the marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open Posterior Filter
open scoped Classical

namespace Trim

variable {I J Ω : Type} [Fintype I] [Fintype J] [MeasurableSpace Ω]
    {T : Grid.Table I} {U : Grid.Table J} {ν : Grid.Law} {e : J ↪ I}
    {c B L E : ℝ} {n : ℕ}

def MeanClose (π : Measure Ω) (T : Ω → Grid.Table I) (U : Ω → Grid.Table J)
    (e : J ↪ I) (ν : Grid.Law) (L : ℝ) (n : ℕ) (E : ℝ) : Prop :=
  ∀ i : Fin n → J, (∃ ω, Grid.Included (U ω) L n i) → ∀ b,
    (∫ ω, variation (T ω) (U ω) e ν i b ∂π) ≤ E

/-- Absolute error with the original factorial normalization. -/
def totalCost (I : Type) [Fintype I] (n : ℕ) (f : (Fin n → I) → (Fin n → Axis) → ℝ) : ℝ :=
  (n.factorial : ℝ)⁻¹ * ∑ i, ∑ b, f i b

theorem totalCost_integral {π : Measure Ω}
    {f : Ω → (Fin n → I) → (Fin n → Axis) → ℝ}
    {g : (Fin n → I) → (Fin n → Axis) → ℝ}
    (h : ∀ i b, Integrable (fun ω => f ω i b) π ∧ (∫ ω, f ω i b ∂π) ≤ g i b) :
    Integrable (fun ω => totalCost I n (f ω)) π ∧
      (∫ ω, totalCost I n (f ω) ∂π) ≤ totalCost I n g := by
  have hi (i : Fin n → I) (_ : i ∈ Finset.univ) :
      Integrable (fun ω => ∑ b, f ω i b) π :=
    integrable_finsetSum _ fun b _ => (h i b).1
  refine ⟨(integrable_finsetSum _ hi).const_mul _, ?_⟩
  unfold totalCost
  rw [integral_const_mul,integral_finsetSum _ hi]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ fun b _ => (h i b).1]
  exact Finset.sum_le_sum fun b _ => (h i b).2

theorem totalCost_const (I : Type) [Fintype I] (n : ℕ) (E : ℝ) :
    totalCost I n (fun _ _ => E) = Chain.tupleCount I n * E := by
  have he : Fintype.card Axis = 6 := by simp [Axis]
  simp only [totalCost,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,
    Fintype.card_fin,he,Nat.cast_pow,Nat.cast_ofNat,Chain.tupleCount,mul_assoc]

theorem table_integrable (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ u, Controlled ν c B (T.signal u))
    (hV : ∀ i b a, Controlled ν c B (T.velocity i b a)) :
    IntegrableTable ν T :=
  fun n i b => (memLp_sampleMixed hc hB hS hV n i b).integrable (by norm_num)

omit [Fintype I] [Fintype J] in
theorem retain_signal (h : Trim T U e L) (hS : ∀ u, Controlled ν c B (T.signal u)) :
    ∀ u, Controlled ν c B (U.signal u) := by
  rintro ⟨i,a⟩
  rw [h.signal]
  exact hS _

omit [Fintype I] [Fintype J] in
theorem retain_velocity (h : Trim T U e L)
    (hV : ∀ i b a, Controlled ν c B (T.velocity i b a)) :
    ∀ i b a, Controlled ν c B (U.velocity i b a) := by
  intro i b a
  rw [h.velocity]
  exact hV _ _ _

def shortTerm (T : Grid.Table I) (U : Grid.Table J) (e : J ↪ I) (ν : Grid.Law)
    (L c B : ℝ) (n : ℕ) (i : Fin n → J) (b : Fin n → Axis) : ℝ :=
  if Grid.Included U L n i then meanPrice I J c B (variation T U e ν i b) else 0

end Trim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
