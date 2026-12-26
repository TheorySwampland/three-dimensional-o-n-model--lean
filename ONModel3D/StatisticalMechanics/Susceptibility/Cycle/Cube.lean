module

public import ONModel3D.StatisticalMechanics.Susceptibility.Cycle.Chart

/-! The dyadic cube as a diagonal sequence of prisms, with all offsets explicit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Cycle

open Filter PhaseDiagram
open Pressure (cubePartition)

variable {N : ℕ+} {i j : Fin N} {β : ℝ}

/-- Offset used by the literal prism in both time and space. -/
def index (k : ℕ) := 2^(k+2) - 3

theorem index_add (k : ℕ) : index k + 3 = 2^(k+2) :=
  Nat.sub_add_cancel (by have h := Nat.lt_two_pow_self (n := k+2); omega)

theorem index_tendsto : Tendsto index atTop atTop :=
  tendsto_atTop_mono (f := id) (fun k => by
    have h := Nat.lt_two_pow_self (n := k+2)
    change k ≤ 2^(k+2) - 3
    omega) tendsto_id

theorem periodic_prism (β : ℝ) (i j : Fin N) (h t : ℝ) (n : ℕ) :
    periodic β i j h t (n+3) = (Prism.fieldPartition β i j h t n n).re := by
  rw [Prism.field_twist]
  rfl

theorem cube_prism (β : ℝ) (i j : Fin N) (h t : ℝ) (k : ℕ) :
    cubePartition β i j h t k =
      (Prism.fieldPartition β i j h t (index k) (index k)).re := by
  rw [cube_periodic, ← periodic_prism]
  congr 1
  exact (index_add k).symm

theorem cube_pos (hβ : 0 ≤ β) (hij : i ≠ j) (h t : ℝ) (k : ℕ) :
    0 < cubePartition β i j h t k := by
  rw [cube_prism]
  exact (Prism.field_real_pos hβ hij h t _ _).2

theorem card_cube (k : ℕ) :
    Fintype.card (DyadicTorus k) = Fintype.card (Prism (index k) (index k)) := by
  rw [Fintype.card_congr (chart k)]
  simp only [Prism, Stiffness.Slab.Plate, Fintype.card_prod, ZMod.card, index_add]

theorem cube_log (β : ℝ) (i j : Fin N) (h t : ℝ) (k : ℕ) :
    Real.log (cubePartition β i j h t k) / Fintype.card (DyadicTorus k) =
      Real.log (Prism.fieldPartition β i j h t (index k) (index k)).re /
        Fintype.card (Prism (index k) (index k)) := by
  rw [cube_prism, card_cube]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Cycle
end
