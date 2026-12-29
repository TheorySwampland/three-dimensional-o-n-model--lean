module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight.Pair

/-! A second moment uses four legs at each marked position.
The orientation of the second sample can change, while the charge
relation within its pair remains the same. -/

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
    {H : I → Site → Site → ℝ} {x y u v : I → Site}

def square (H : I → Site → Site → ℝ) (x y u v : I → Site) (s : Bool) :=
  ∏ i, ((if s then H i (x i) (y i) * H i (u i) (v i) else 0) +
      H i (x i) (u i) * H i (y i) (v i) + H i (x i) (v i) * H i (y i) (u i))

private def marks (s t : Bool) : Fin 4 → Bool := ![false,s,t,sign t s]

private theorem marked (s t r : Bool) :
    (sign (marks s t 0) r ≠ sign (marks s t 1) r ↔ s = true) ∧
      (sign (marks s t 2) r ≠ sign (marks s t 3) r ↔ s = true) := by
  cases s <;> cases t <;> cases r <;> decide

private theorem multiply (q : I → Bool) (x y u v : I → Site) (s t : Bool) :
    (∏ j, flip (marks s t j) (charge q (![x,y,u,v] j))) =
      double (double (charge q x) (charge q y) s)
        (double (charge q u) (charge q v) s) t := by
  cases s <;> cases t <;>
    simp [Fin.prod_univ_succ,marks,sign,double,flip,mul_assoc] <;> exact mul_comm _ _

theorem Region.four (h : Region ν z D U H) (q : I → Bool)
    (hx : In U x) (hy : In U y) (hu : In U u) (hv : In U v) (s t : Bool) :
    Price ν z D (⋃ i, U i)
      (double (double (charge q x) (charge q y) s)
        (double (charge q u) (charge q v) s) t)
      (Fintype.card I * 4) (square H x y u v s) := by
  let X : Fin 4 → I → Site := ![x,y,u,v]
  let L (i : I) (j k : Fin 4) := H i (X j i) (X k i)
  have hm : ∀ j, In U (X j) := by
    intro j
    fin_cases j
    · exact hx
    · exact hy
    · exact hu
    exact hv
  have hn := h.price q X (marks s t) hm (fun i => cost s (L i))
    (fun i => assign (fun _ _ => h.lower i _ _) (fun _ _ => h.symm i _ _)
      (marked s t (q i)).1 (marked s t (q i)).2)
  unfold X at hn
  rw [multiply,Fintype.card_fin] at hn
  exact hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight
end
