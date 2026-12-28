module

public import ONModel3D.QuantumFieldTheory.Infrastructure.CFT.Primary
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Abel

/-! The spin `n+1` rotation law in three dimensions. Contracting the first
index gives two copies from the vector index and one from each remaining
index by symmetry and tracelessness. This calculation works within an
energy interval without assuming energy eigenvectors. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Unitarity

open QFTInfra.CFT
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- On the finite energy domain, radial translations and special
conformal generators are adjoints with the Euclidean commutator. -/
structure Relations (A : ConformalAction 2 V) : Prop where
  adjoint : ∀ i u v, ⟪A.P i u, v⟫_ℂ = ⟪u, A.K i v⟫_ℂ
  commutator : ∀ i j u, A.K i (A.P j u) - A.P j (A.K i u) =
    (2 : ℂ) • ((if i = j then A.D u else 0) - A.M i j u)

/-- A Cartesian spin multiplet with one distinguished index. The
remaining slots need only be exchanged with the distinguished slot. -/
structure Tensor (A : ConformalAction 2 V) (n : ℕ) where
  entry : Fin 3 → (Fin n → Fin 3) → V
  symmetric : ∀ i I a, entry (I a) (Function.update I a i) = entry i I
  traceless : ∀ I a, ∑ j, entry j (Function.update I a j) = 0
  rotation : ∀ i j k I, A.M i j (entry k I) =
    ((if k = j then entry i I else 0) - (if k = i then entry j I else 0)) +
      ∑ a, ((if I a = j then entry k (Function.update I a i) else 0) -
            (if I a = i then entry k (Function.update I a j) else 0))

namespace Tensor

variable {A : ConformalAction 2 V} {n : ℕ} (T : Tensor A n)

private theorem slot (i : Fin 3) (I : Fin n → Fin 3) (a : Fin n) :
    (∑ j, ((if I a = j then T.entry j (Function.update I a i) else 0) -
           (if I a = i then T.entry j (Function.update I a j) else 0))) = T.entry i I := by
  rw [Finset.sum_sub_distrib, Finset.sum_ite_irrel]
  simp [T.traceless, T.symmetric]

theorem contract (i : Fin 3) (I : Fin n → Fin 3) :
    ∑ j, A.M i j (T.entry j I) = (n+2) • T.entry i I := by
  simp only [T.rotation, ite_true, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin 3)) (t := Finset.univ (α := Fin n))]
  simp only [T.slot, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, add_smul]
  abel

/-- Contract the translation generator with the distinguished index. -/
noncomputable def divergence (I : Fin n → Fin 3) : V := ∑ i, A.P i (T.entry i I)

def Primary : Prop := ∀ i j I, A.K i (T.entry j I) = 0

theorem lower_divergence (h : Relations A) (hp : T.Primary) (i : Fin 3) (I : Fin n → Fin 3) :
    A.K i (T.divergence I) =
      (2 : ℂ) • (A.D (T.entry i I) - (n+2) • T.entry i I) := by
  have he (j : Fin 3) : A.K i (A.P j (T.entry j I)) =
      (2 : ℂ) • ((if i = j then A.D (T.entry j I) else 0) - A.M i j (T.entry j I)) := by
    simpa only [hp i j I, map_zero, sub_zero] using h.commutator i j (T.entry j I)
  simp only [divergence, map_sum, he, ← Finset.smul_sum, Finset.sum_sub_distrib, T.contract,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end Tensor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Unitarity
