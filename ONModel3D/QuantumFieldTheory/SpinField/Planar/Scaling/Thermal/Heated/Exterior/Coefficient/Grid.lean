module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Cells
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Grid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # The labelled bond mass as a sum of spatial integrals

Split a bond assignment into its direction word and its site word.
The lattice indicator is retained in the integrand. Even after rounding,
every contributing configuration lies in the common enlarged ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient.Grid

open Critical MeasureTheory QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Dose.Forest
open Stress (position)
open Current.Lattice.Contact (integral_cells position_cell)

variable {M R n : ℕ}

theorem inside (hR : 0 < R) (X : Config 2 n)
    (hX : ∀ i, Collision.cell (reciprocal R hR) (X i) ∈ box ((M+1)*R)) :
    X ∈ Metric.closedBall 0 ((M:ℝ)+2) := by
  rw [Metric.mem_closedBall,dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  let r := reciprocal R hR
  let x := Collision.cell r (X i)
  have hx : ‖position r x‖ ≤ M + (1:ℝ) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    have ht := (norm_le_pi_norm x j).trans (mem_box_norm.mp (hX i))
    simp only [position, norm_mul, Real.norm_eq_abs, abs_of_pos r.property,Real.norm_eq_abs]
    have hh : |(x j:ℝ)| ≤ (R:ℝ) * (M + 1:ℝ) := by
      rw [← Real.norm_eq_abs]
      simpa only [Int.norm_cast_real,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_comm] using ht
    exact (inv_mul_le_iff₀ (Nat.cast_pos.mpr hR)).mpr hh
  have hr : r.val ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hR)
  have hu := (position_cell r (X i)).trans hr
  rw [norm_sub_rev] at hu
  linarith only [hx,hu,norm_le_norm_sub_add (X i) (position r x)]

theorem split (M R : ℕ) (U : (Fin n → LatticeBond) → ℝ) :
    (∑ x ∈ positions (Fin n) M R, U x) =
      ∑ j : Fin n → Fin 3, ∑ p ∈ Fintype.piFinset (fun _ : Fin n => box ((M+1)*R)),
        (↑(positions (Fin n) M R) : Set _).indicator U (fun i => (p i,j i)) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun x _ => (fun i => (x i).2,fun i => (x i).1))
    (fun t _ i => (t.2 i,t.1 i)) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
  · intro x hx
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Fintype.mem_piFinset.mpr fun i =>
      (Finset.mem_product.mp (Fintype.mem_piFinset.mp hx i)).1⟩
  · intro t ht
    exact Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp (Finset.mem_product.mp ht).2 i,
        Finset.mem_univ _⟩
  exact fun x hx => (Set.indicator_of_mem (show x ∈ (↑(positions (Fin n) M R) : Set _)
    from hx) U).symm

theorem mass_eq (M : ℕ) (hR : 0 < R) (U : (Fin n → LatticeBond) → ℝ) :
    mass M R U = ∑ j : Fin n → Fin 3, ∫ X : Config 2 n in Metric.closedBall 0 ((M:ℝ)+2),
      (↑(positions (Fin n) M R) : Set _).indicator U
        (fun i => (Collision.cell (reciprocal R hR) (X i),j i)) := by
  rw [mass,split,Fintype.card_fin,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  let V := (↑(positions (Fin n) M R) : Set _).indicator U
  let f (p : Fin n → Site) := V (fun i => (p i,j i))
  let s := Fintype.piFinset (fun _ : Fin n => box ((M+1)*R))
  have hv (x : Fin n → LatticeBond) (h : V x ≠ 0) : ∀ i, (x i).1 ∈ box ((M+1)*R) := by
    have hx : x ∈ positions (Fin n) M R := by
      by_contra hn
      exact h (Set.indicator_of_notMem hn _)
    exact fun i => (Finset.mem_product.mp (Fintype.mem_piFinset.mp hx i)).1
  have hs (p) (hp : p ∉ s) : f p = 0 := by
    by_contra hn
    exact hp (Fintype.mem_piFinset.mpr (hv _ hn))
  have hf (X : Config 2 n) (hx : X ∉ Metric.closedBall 0 ((M:ℝ)+2)) :
      f (Collision.cell (reciprocal R hR) ∘ X) = 0 := by
    by_contra hn
    exact hx (inside hR X (hv _ hn))
  change (∑ p ∈ s, f p) / _ =
    ∫ X : Config 2 n in Metric.closedBall 0 ((M:ℝ)+2), f (Collision.cell (reciprocal R hR) ∘ X)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hf,integral_cells _ f hs]
  simp only [reciprocal,inv_pow,div_eq_inv_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient.Grid
end
