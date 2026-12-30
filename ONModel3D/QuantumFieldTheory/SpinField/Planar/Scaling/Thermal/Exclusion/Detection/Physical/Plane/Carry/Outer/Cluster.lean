module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Channel.Slot

/-! A common box encloses two opposite insertions. The first
prediction in this box costs the product of the individual
prices at a smaller radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open StatisticalMechanics PhaseDiagram
open Detection.Positive Detection.Positive.Cross
open Positive.Cross.Signed (Sector Label)
open Selection.Threshold (Fiber)
open NonGaussian (betaChi)
open Stress.Fixed (IsBoundedObservable prediction prediction_nonneg prediction_smul)
open Stress.Fixed.Construction (boxWord)
open Stress.Fixed.Construction.WallGate (cost_inner)
open Stress.Fixed.Gap.Compact (ApartAt)
open Stress.Fixed.Gap.Infinity (product_price)
open Density (vertical Paid)
open Delete.Exterior (radius_limit)
open Boundary (centered)
open scoped Classical Topology

namespace Outer

variable {ι : Type*} {l : Filter ι} {N c : ι → ℕ} {X Y : ι → Reading}
    {b δ : ℝ} {n q r : ℕ}

def pairAt (n : ℕ) (X Y : Reading) : Reading :=
  fun σ => vertical n X σ * vertical (-(n:ℤ)) Y σ

private def feet (n : ℕ) : Fin 2 → Site :=
  ![Pi.single 2 (n:ℤ),Pi.single 2 (-(n:ℤ))]

private theorem apart (hg : 16*q < n) : ApartAt (feet n) (fun _ => q) := by
  have he : 10 * ((q:ℝ) + q) < dist (feet n 0) (feet n 1) := by
    refine lt_of_lt_of_le ?_ (dist_le_pi_dist _ _ 2)
    have ht : 16*(q:ℝ) < n := by exact_mod_cast hg
    simp only [feet,Matrix.cons_val_zero,Matrix.cons_val_one,Pi.single_eq_same,Int.dist_eq,
      Int.cast_neg,Int.cast_natCast]
    exact lt_of_lt_of_le (by linarith only [ht,Nat.cast_nonneg (α := ℝ) q])
      (le_abs_self _)
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact he
  · rwa [dist_comm]
  exact (hij rfl).elim

private theorem inside (hr : n+4*q < r) (i : Fin 2) :
    move (feet n i) (box (4*q)) ⊆ box (r-1) := by
  intro x hx
  refine (Pressure.box_mem_iff _ _).mpr fun j => ?_
  have he := Stiffness.Geometry.mem_move_box.mp hx j
  fin_cases i
  · change |x j - (Pi.single 2 (n:ℤ):Site) j| ≤ _ at he
    simp only [Pi.single_apply,abs_le] at he
    split at he <;> omega
  change |x j - (Pi.single 2 (-(n:ℤ)):Site) j| ≤ _ at he
  simp only [Pi.single_apply,abs_le] at he
  split at he <;> omega

theorem product_bound :
    ∃ D > (0:ℝ), ∀ {n q r : ℕ}, 2 ≤ q → 16*q < n → 2*n < r →
      ∀ {X Y : Reading}, IsBoundedObservable X → DependsOn X (box q : Set Site) →
        IsBoundedObservable Y → DependsOn Y (box q : Set Site) →
        DependsOn (pairAt n X Y) (box r : Set Site) ∧
        prediction (pairAt n X Y) r ≤ D * (prediction X q * prediction Y q) := by
  obtain ⟨C,hC,hc⟩ := cost_inner Current.bounded_twist
  refine ⟨C^2,by positivity,?_⟩
  intro n q r hq hg hr X Y hX hx hY hy
  have hi := inside (show n+4*q < r by omega)
  have hs (i : Fin 2) : move (feet n i) (box q) ⊆ box r :=
    (Finset.map_subset_map.mpr (Critical.Cut.box_subset (by omega))).trans
      ((hi i).trans (Critical.Cut.box_subset (by omega)))
  constructor
  · intro σ τ e
    exact congrArg₂ (· * ·)
      ((Stress.Fixed.shift_dependsOn hx (feet n 0)).mono (Finset.coe_subset.mpr (hs 0)) e)
      ((Stress.Fixed.shift_dependsOn hy (feet n 1)).mono (Finset.coe_subset.mpr (hs 1)) e)
  have hp := product_price (X := ![X,Y]) (apart hg) (fun _ => by omega)
    (by omega : 0 < r) hi hC (fun _ => hc _ hq)
    (by intro i; fin_cases i; exact hX; exact hY)
    (by intro i; fin_cases i; exact hx; exact hy)
  have he : boxWord (feet n) ![X,Y] = pairAt n X Y := by
    funext σ
    rw [boxWord,Fin.prod_univ_two]
    rfl
  simpa only [he,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using hp

end Outer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
