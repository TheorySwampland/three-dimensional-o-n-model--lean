module

public import ONModel3D.StatisticalMechanics.Cylinder.Band.Monotone
import Mathlib.Tactic

/-! Stationarity and cubic symmetries of a single spin component on
the finite prism. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band

open MeasureTheory PhaseDiagram
open Periodic (T law)
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (step step_zero step_one step_two fold flip swap)
open QuantumFieldTheory.SpinField.Critical (PreservesBonds integral_torusLaw_affine)

variable {N L : ℕ+} {n : ℕ} [NeZero n] {β : ℝ}

def site (β : ℝ) (i : Fin N) (x : T n L) : ℝ :=
  ∫ σ, (σ 0).val i * (σ x).val i ∂law N L β n

omit [NeZero n] in
theorem continuous_site (i : Fin N) (x : T n L) :
    Continuous (fun σ : T n L → Spin N => (σ x).val i) :=
  (EuclideanSpace.proj i).continuous.comp (continuous_subtypeVal.comp (continuous_apply _))

theorem site_shift (β : ℝ) (i : Fin N) (x y : T n L) :
    (∫ σ, (σ x).val i * (σ y).val i ∂law N L β n) = site β i (y-x) := by
  have h := (stationary_torusLaw N β (prismMap n L.val)).integral_shift x
    ((continuous_site i 0).mul (continuous_site i (y-x)))
  simpa only [site,Pi.mul_apply,torusShift,add_zero,add_sub_cancel] using h

theorem site_map (β : ℝ) (i : Fin N) {e : T n L ≃+ T n L} {π : Equiv.Perm (Fin 3)}
    (he : PreservesBonds (prismMap n L.val) e π) (x : T n L) :
    site β i (e x) = site β i x := by
  have h := integral_torusLaw_affine _ _ _ he 0 β (fun σ => (σ 0).val i * (σ x).val i)
  simpa only [site,zero_add,map_zero] using h

theorem site_time (β : ℝ) (i : Fin N) (t : ZMod n) (x y : ZMod L.val) :
    site (L := L) β i (-t,x,y) = site (L := L) β i (t,x,y) := by
  refine site_map (L := L) β i (e := flip) (π := Equiv.refl _) (fun j => ?_) (t,x,y)
  change flip (step (prismMap n L.val) j) = step (prismMap n L.val) j ∨
    flip (step (prismMap n L.val) j) = -step (prismMap n L.val) j
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  · right; rw [step_zero]; ext <;> simp [FixedCenter.Large.Spectrum.flip]
  · left; rw [step_one]; ext <;> simp [FixedCenter.Large.Spectrum.flip]
  · left; rw [step_two]; ext <;> simp [FixedCenter.Large.Spectrum.flip]

theorem site_side (β : ℝ) (i : Fin N) (t : ZMod n) (x y : ZMod L.val) :
    site (L := L) β i (t,-x,y) = site (L := L) β i (t,x,y) :=
  site_map (L := L) β i (fold_bonds n L.val) (t,x,y)

theorem site_swap (β : ℝ) (i : Fin N) (t : ZMod n) (x y : ZMod L.val) :
    site (L := L) β i (t,y,x) = site (L := L) β i (t,x,y) := by
  refine site_map (L := L) β i (e := swap) (π := Equiv.swap 1 2)
    (fun j => Or.inl ?_) (t,x,y)
  change swap (step (prismMap n L.val) j) = step (prismMap n L.val) (Equiv.swap 1 2 j)
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  · rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),step_zero]
    rfl
  · rw [Equiv.swap_apply_left,step_one,step_two]
    rfl
  rw [Equiv.swap_apply_right,step_two,step_one]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band
end
