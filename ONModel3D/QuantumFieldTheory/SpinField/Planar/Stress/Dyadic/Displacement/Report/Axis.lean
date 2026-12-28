module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Prediction

/-!
# Coordinate decomposition of a centrally odd test
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)
open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

def flip (i : Fin 3) (X : Observable) : Observable :=
  fun σ => X (σ ∘ (Parity.axial i).point)

def swap (i : Fin 3) (x : Site) : Site := x ∘ Equiv.swap 0 i

def rotate (i : Fin 3) (X : Observable) : Observable := fun σ => X (σ ∘ swap i)

theorem swap_mem (i : Fin 3) {x : Site} (hx : x ∈ box r) : swap i x ∈ box r := by
  rw [box_mem_iff]
  exact fun j => coord_le hx (Equiv.swap 0 i j)

theorem swap_flip (i : Fin 3) (x : Site) :
    (Parity.axial 0).point (swap i x) = swap i ((Parity.axial i).point x) := by
  funext j
  have he : Equiv.swap 0 i j = i ↔ j = 0 := by
    constructor
    · intro h
      apply (Equiv.swap 0 i).injective
      rw [h, Equiv.swap_apply_left]
    · rintro rfl
      exact Equiv.swap_apply_left _ _
  simp only [Parity.point, Parity.axial, swap, Function.comp_apply, decide_eq_true_eq, he]

theorem rotate_prediction (i : Fin 3) (X : Observable) (L : ℕ) :
    prediction (rotate i X) L = prediction X L := by
  have he : signedPermutation (Equiv.swap 0 i) (direction ∘ fun _ => true) = swap i := by
    funext x j
    simp [signedPermutation, swap, direction]
  have h := prediction_signedPermutation X L (Equiv.swap 0 i) (fun _ => true)
  rw [he] at h
  exact h

theorem flip_test (hX : Test r X) (i : Fin 3) : Test r (flip i X) := by
  refine ⟨hX.bounded.reindex _, ?_, ?_, ?_⟩
  · exact fun _ _ h => hX.support fun u hu => h _ ((Parity.axial i).mem hu)
  · intro O hO σ τ hστ
    exact hX.invariant O hO (σ ∘ (Parity.axial i).point) (τ ∘ (Parity.axial i).point)
      fun u => hστ _
  · intro σ
    unfold flip
    rw [← hX.odd]
    apply congrArg X
    funext x
    apply congrArg σ
    funext j
    simp only [Parity.point, Parity.full, ite_true]
    split <;> simp

theorem part (hX : Test r X) (i : Fin 3) : Test r (X - flip i X) (.axial i) := by
  have ht := hX.sub (flip_test hX i)
  refine ⟨ht.bounded, ht.support, fun O _ => ht.invariant O (Set.mem_univ _), ?_⟩
  intro σ
  have he : (σ ∘ (Parity.axial i).point) ∘ (Parity.axial i).point = σ :=
    funext fun x => congrArg σ ((Parity.axial i).involutive x)
  simp only [Pi.sub_apply, flip, he, neg_sub]

theorem rotate_test (i : Fin 3) (hX : Test r X (.axial i)) :
    Test r (rotate i X) (.axial 0) := by
  refine ⟨hX.bounded.reindex _, ?_, ?_, ?_⟩
  · exact fun _ _ h => hX.support fun u hu => h _ (swap_mem i hu)
  · intro O hO σ τ hστ
    exact hX.invariant O hO (σ ∘ swap i) (τ ∘ swap i) fun u => hστ _
  · intro σ
    unfold rotate
    rw [← hX.odd]
    exact congrArg X (funext fun x => congrArg σ (swap_flip i x))

theorem telescoping (hX : Test r X) :
    X + X = (X - flip 0 X) + (flip 0 X - flip 1 (flip 0 X)) +
      (flip 1 (flip 0 X) - flip 2 (flip 1 (flip 0 X))) := by
  have he : flip 2 (flip 1 (flip 0 X)) = -X := by
    funext σ
    unfold flip
    rw [Pi.neg_apply, ← hX.odd]
    apply congrArg X
    funext x
    apply congrArg σ
    funext j
    fin_cases j <;> simp [Parity.full, Parity.point, Parity.axial]
  rw [he, sub_add_sub_cancel, sub_add_sub_cancel, sub_neg_eq_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report
end
