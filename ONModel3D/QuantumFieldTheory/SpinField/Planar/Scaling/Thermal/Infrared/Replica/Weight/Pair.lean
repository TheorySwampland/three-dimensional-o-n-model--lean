module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight.Region

/-! Two labelled copies of a word at a fixed slot. Same
signs rule out the short edge, while opposite signs allow one factor
of the two-point envelope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight

open Finset

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length.Return (Active)
open Matching (charge)
open NonGaussian (twoPoint)
open NonGaussian.Dipole (corr corr_inv)
variable {ν : Collision.State} {z D C B : ℝ} {P Q : XY.Charge Site}
    {S T : Set Site} {n m : ℕ}

variable {I : Type} [Fintype I] {U : I → Set Site}
    {H : I → Site → Site → ℝ} {x y : I → Site} {s : Bool}

def short (H : I → Site → Site → ℝ) (x y : I → Site) (s : Bool) :=
  ∏ i, if s then H i (x i) (y i) else 1

def double (P Q : XY.Charge Site) (s : Bool) := P * flip s Q

theorem Region.pair (h : Region ν z D U H) (q : I → Bool)
    (hx : In U x) (hy : In U y) (s : Bool) :
    Price ν z D (⋃ i, U i) (double (charge q x) (charge q y) s)
      (Fintype.card I * 2) (short H x y s) := by
  let X : Fin 2 → I → Site := ![x,y]
  let b : Fin 2 → Bool := ![false,s]
  let B : I → ℝ := fun i => if s then H i (x i) (y i) else 1
  have hu : ∀ k, In U (X k) := by
    intro k
    fin_cases k
    · exact hx
    exact hy
  have hp (i) : 1 ≤ B i := by
    unfold B
    split
    · exact h.lower _ _ _
    exact le_rfl
  suffices hh : Price ν z D (⋃ i, U i) (∏ j, flip (b j) (charge q (X j)))
      (Fintype.card I * Fintype.card (Fin 2)) (∏ i, B i) by
    rw [Fin.prod_univ_two,Fintype.card_fin] at hh
    exact hh
  refine h.price q X b hu B fun i => ⟨![B i,1],?_,?_,?_⟩
  · intro j
    fin_cases j
    · exact hp i
    exact le_rfl
  · intro j k hjk
    have hn : j ≠ k := fun he => hjk (he ▸ rfl)
    cases s with
    | false =>
      fin_cases j <;> fin_cases k <;> exact (hjk rfl).elim
    | true =>
      fin_cases j <;> fin_cases k
      · exact (hn rfl).elim
      · exact (mul_one (H i (x i) (y i))).symm.le
      · exact (h.symm i (y i) (x i)).le.trans (one_mul (H i (x i) (y i))).symm.le
      exact (hn rfl).elim
  rw [Fin.prod_univ_two]
  exact (mul_one _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight
end
