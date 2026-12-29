module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Jump
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Second

/-! A table increment changes only the local letter at the translated
center. The exterior table remains at precisely the same lattice
sites in the first and the mixed second differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk

open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Construction (boxWord)
open Stress.Fixed.Shell.Slide (bounded_delta bounded_shift)
open QFTInfra.LatticeMaximalCorrelation (incr)
open QFTInfra.LatticeMaximalCorrelation renaming shift → moveReading

variable {m n : ℕ} {H : Observable} {X : Fin m → Observable} {x : Fin m → Site}

theorem shifted_letter (H : Observable) (X : Fin m → Observable) (x : Fin m → Site)
    (k : Fin m) (u : Site) :
    value H (Function.update x k (x k + u)) X =
      value H x (Function.update X k (moveReading u (X k))) := by
  have he : boxWord (Function.update x k (x k + u)) X =
      boxWord x (Function.update X k (moveReading u (X k))) := by
    funext σ
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : i = k
    · rw [h,Function.update_self,Function.update_self]
      apply congrArg (X k)
      funext z
      exact congrArg σ (add_assoc ..)
    rw [Function.update_of_ne h,Function.update_of_ne h]
  rw [value,value,he]

def letter (X : Fin m → Observable) (k : Fin m) (u : Site) (b : ℝ) :=
  Function.update X k (b • incr u (X k))

theorem letter_bounded (hX : ∀ i, IsBoundedObservable (X i)) (k : Fin m)
    (u : Site) (b : ℝ) (i : Fin m) : IsBoundedObservable (letter X k u b i) := by
  unfold letter
  by_cases he : i = k
  · rw [he,Function.update_self]
    exact (bounded_delta (hX k) _).smul _
  rw [Function.update_of_ne he]
  exact hX i

theorem shifted_value (hH : IsBoundedObservable H) (hX : ∀ i, IsBoundedObservable (X i))
    (x : Fin m → Site) (k : Fin m) (u : Site) (b : ℝ) :
    b * (value H (Function.update x k (x k + u)) X - value H x X) =
      value H x (letter X k u b) := by
  rw [shifted_letter,letter,incr,value_smul,← value_sub hX k (bounded_shift (hX k) u)
    (hX k) hH,Function.update_eq_self]

def move (e : Fin n ≃ Fin m × Fin 3) (w : ℕ) (x : Fin m → Site)
    (z : Fin n → ℤ) (k : Fin m) : Site :=
  fun j => x k j + z (e.symm (k,j)) * w

def edge (e : Fin n ≃ Fin m × Fin 3) (w : ℕ) (i : Fin n) : Site :=
  Pi.single (e i).2 (w:ℤ)

theorem shift_edge (e : Fin n ≃ Fin m × Fin 3) (w : ℕ) (x : Fin m → Site)
    (z : Fin n → ℤ) (i : Fin n) :
    move e w x (Function.update z i (z i+1)) =
      Function.update (move e w x z) (e i).1 (move e w x z (e i).1 + edge e w i) := by
  funext k j
  by_cases hk : k = (e i).1
  · subst k
    rw [Function.update_self]
    by_cases hj : j = (e i).2
    · subst j
      simp [move,edge,add_mul,add_assoc]
    have hne : e.symm ((e i).1,j) ≠ i := fun he =>
      hj (congrArg Prod.snd (e.symm_apply_eq.mp he))
    simp [move,edge,hj,hne]
  have hne : e.symm (k,j) ≠ i := fun he => hk (congrArg Prod.fst (e.symm_apply_eq.mp he))
  rw [Function.update_of_ne hk,move,move,Function.update_of_ne hne]

def lattice (e : Fin n ≃ Fin m × Fin 3) (w : ℕ) (x : Fin m → Site)
    (H : Observable) (X : Fin m → Observable) (z : Fin n → ℤ) :=
  value H (move e w x z) X

theorem increment (hH : IsBoundedObservable H) (hX : ∀ i, IsBoundedObservable (X i))
    (e : Fin n ≃ Fin m × Fin 3) (w : ℕ) (x : Fin m → Site) (b : ℝ) (i : Fin n) :
    step b (lattice e w x H X) i =
      lattice e w x H (letter X (e i).1 (edge e w i) b) := by
  funext z
  rw [step,lattice,lattice,shift_edge,shifted_value hH hX]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk
end
