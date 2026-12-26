module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Positive
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Symmetry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Energy
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Fee

/-! Choose the finite windows for all labels on the same grid. An
inactive label contributes a zero row until its scale lies strictly
between the inner and outer cutoffs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window

open Critical Scaling Scaling.Collision NonGaussian Filter QFTInfra.Foundation
open Estimate (Pair green)
open Gram (physical g f b)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}

open Ordered
variable {P Q : Pair} {p q C B H : ℝ} {i j : Item H}

open Classical

def unitPlan : Plan := ⟨{0},fun _ => 1, by simp, by simp⟩

def pick (ν : State) (z : UnitFn) (μ : FieldLaw 2) (Δ : ℝ) (k : ℕ) (i : Item H) :=
  if h : ∃ W, Fits ν z μ Δ k i.1 W i.2.Y then h.choose else unitPlan

theorem picked (h : Quad.Data ν S z μ Δ α) (i : Item H) (hi : 0 < i.1) :
    ∀ᶠ k in atTop, Fits ν z μ Δ k i.1 (pick ν z μ Δ k i) i.2.Y := by
  filter_upwards [window h i.2.good ⟨_,hi⟩] with k hk
  obtain ⟨W,_,hW⟩ := hk
  have he : ∃ V, Fits ν z μ Δ k i.1 V i.2.Y := ⟨W,hW⟩
  rw [pick,dite_eq_left he]
  exact he.choose_spec

def factor (Δ p q : ℝ) (i : Item H) :=
  if Valid H p i.1 q then ((green Δ i.1)^2)⁻¹ else 0

def grid (ν : State) (z : UnitFn) (μ : FieldLaw 2) (Δ α p q : ℝ) (P Q : Pair)
    (k : ℕ) (i j : Item H) :=
  factor Δ p q i * factor Δ p q j *
    form ν z k (p • P) (q • Q) (pick ν z μ Δ k i) (pick ν z μ Δ k j) / fee Δ α p q

theorem grid_eq (ν : State) (z : UnitFn) (μ : FieldLaw 2) (Δ α : ℝ) (P Q : Pair)
    (k : ℕ) (hi : Valid H p i.1 q) (hj : Valid H p j.1 q) :
    grid ν z μ Δ α p q P Q k i j = actual ν z Δ α P Q p q i.1 j.1 k
      (pick ν z μ Δ k i) (pick ν z μ Δ k j) := by
  simp only [grid, actual, factor, ite_eq_left hi, ite_eq_left hj, div_eq_mul_inv,
    mul_inv_rev]
  ring

theorem grid_symm (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (μ : FieldLaw 2)
    (Δ α p q : ℝ) (P Q : Pair) (k : ℕ) (i j : Item H) :
    grid ν z μ Δ α p q P Q k i j = grid ν z μ Δ α p q P Q k j i := by
  rw [grid,grid,symm hν,mul_comm (factor _ _ _ i)]

theorem grid_psd (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (μ : FieldLaw 2)
    (Δ α : ℝ) (hp : 0 < p) (hq : 0 < q) (P Q : Pair) (k : ℕ) :
    Gram.PSD (grid (H := H) ν z μ Δ α p q P Q k) := by
  intro J _ x c
  have ht := psd hν z k (p • P) (q • Q) J (fun u => pick ν z μ Δ k (x u))
    (fun u => c u * factor Δ p q (x u))
  refine (div_nonneg ht (fee_pos Δ α hp hq).le).trans_eq ?_
  simp only [Finset.sum_div,grid]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window
end
