module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Expansion

/-! # Reexpressing sensor derivatives on a common set of rigid axes -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

section
variable {α β : Type*} [Fintype α] [Fintype β]

private theorem interchange (F : β → ℝ) (G : α → ℝ) (K : α → β → ℝ) :
    (∑ i, (∑ j, K i j * F j) * G i) =
      ∑ j, F j * (∑ i, K i j * G i) := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

end

private theorem sumTwo (f : Label × Label → ℝ) :
    (∑ x, f x) = ∑ a, ∑ b, f (a,b) := Fintype.sum_prod_type f

private theorem sumThree (f : Label × Label × Label → ℝ) :
    (∑ x, f x) = ∑ a, ∑ b, ∑ c, f (a,b,c) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => sumTwo (fun b => f (a,b))

namespace Table
variable {α : Type*} (D : Table α)

def pairAt (i j : α) (X Y : Motion) : ℝ :=
  ∑ a, ∑ b, value (D.test i a) X * value (D.test j b) Y * D.pair i j a b

def tripleAt (i j k : α) (X Y Z : Motion) : ℝ :=
  ∑ a, ∑ b, ∑ c, value (D.test i a) X * value (D.test j b) Y * value (D.test k c) Z *
    D.triple i j k a b c

theorem readPair_global (i j : α) {T : PairForm} (h : PairChain T) :
    D.readPair i j T = ∑ a, ∑ b, T (probe a) (probe b) * D.pairAt i j (probe a) (probe b) := by
  have he := interchange
    (fun b : Label × Label => T (probe b.1) (probe b.2))
    (fun a : Label × Label => D.pair i j a.1 a.2)
    (fun a b => value (D.test i a.1) (probe b.1) * value (D.test j a.2) (probe b.2))
  simp only [sumTwo] at he
  exact (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    congrArg (· * D.pair i j a b) (h.all (D.test i a) (D.test j b))).trans he

theorem readTriple_global (i j k : α) {T : TripleForm} (h : TripleChain T) :
    D.readTriple i j k T =
      ∑ a, ∑ b, ∑ c, T (probe a) (probe b) (probe c) *
        D.tripleAt i j k (probe a) (probe b) (probe c) := by
  have he := interchange
    (fun b : Label × Label × Label => T (probe b.1) (probe b.2.1) (probe b.2.2))
    (fun a : Label × Label × Label => D.triple i j k a.1 a.2.1 a.2.2)
    (fun a b => value (D.test i a.1) (probe b.1) * value (D.test j a.2.1) (probe b.2.1) *
      value (D.test k a.2.2) (probe b.2.2))
  simp only [sumThree] at he
  exact (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => congrArg (· * D.triple i j k a b c)
      (h.all (D.test i a) (D.test j b) (D.test k c))).trans he

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
