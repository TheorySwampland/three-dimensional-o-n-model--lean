module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Mixed.Window
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Quad

/-! The two-point readings of plateau/spread.md, (1), across a gap: a leg with the
lattice Laplacian is paid by the energy, and the energy bounds one Laplacian with the
square root by the reflection Cauchy inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle

open MeasureTheory
open Duration (Window two)
open Fourth (green green_comm green_charge green_laplace lap_sum lap_reverse)
open Infrared (scalarLaplace)
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)
open Radial (rad lap)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {f f' q q' : Window} {A B E s : ℝ} {D : ℕ}

theorem sum_sum_le (f g : Window) (u : Site → Site → ℝ)
    (h : ∀ x ∈ f.support, ∀ y ∈ g.support, |u x y| ≤ s) :
    |f.sum fun x a => a * g.sum fun y b => b * u x y| ≤ mass f * mass g * s := by
  calc _ ≤ ∑ x ∈ f.support, |f x| * ∑ y ∈ g.support, |g y| * s := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (h x hx y hy) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul, ← mul_assoc, mass_eq, mass_eq]

theorem two_comm (hs : IsSpinSymmetric ν) (hij : i ≠ j) (f g : Window) :
    two i j ν f g = two i j ν g f := by
  rw [two_green hs hij, two_green hs hij, green_comm]

variable (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
include h hij

theorem two_twice (f g : Window)
    (hs : ∀ x ∈ f.support, ∀ y ∈ g.support, |lap (lap (charge i j 1 ν)) (y - x)| ≤ s) :
    |two i j ν (scalarLaplace f) (scalarLaplace g)| ≤ mass f * mass g * s := by
  rw [two_green (Current.signed h).2.1 hij, green_laplace h i j]
  exact sum_sum_le f g _ hs

theorem two_once (f g : Window)
    (hs : ∀ x ∈ f.support, ∀ y ∈ g.support, |lap (charge i j 1 ν) (y - x)| ≤ s) :
    |two i j ν (scalarLaplace f) g| ≤ mass f * mass g * s := by
  rw [two_green (Current.signed h).2.1 hij, green_charge h i j, Energy.sum_scalarLaplace]
  simp only [lap_sum (fun y x => charge i j 1 ν (y - x)), lap_reverse]
  exact sum_sum_le f g _ hs

omit hij in
theorem energy_nonneg (hD : 2 ≤ D) : 0 ≤ lap (lap (charge i j 1 ν)) (axis D) :=
  (Energy.base h i j).inserted.axis_nonneg (by omega)

omit hij in
theorem energy_far (hD : 2 ≤ D) {z : Site} (hz : D ≤ rad z) :
    |lap (lap (charge i j 1 ν)) z| ≤ lap (lap (charge i j 1 ν)) (axis D) := by
  have hb := (Energy.base h i j).inserted
  exact (hb.dominated (by omega)).trans (hb.axis_antitone (by omega) hz)

omit hij in
theorem root_le (hD : 2 ≤ D) {z : Site} (hz : D ≤ rad z) :
    |lap (charge i j 1 ν) z| ≤ √(lap (lap (charge i j 1 ν)) (axis D) * (750 / D)) := by
  have hb := Energy.base h i j
  refine Real.abs_le_sqrt ((hb.cross (by omega)).trans ?_)
  refine mul_le_mul (hb.inserted.axis_antitone (by omega) hz) ?_ (hb.axis_nonneg (by omega))
    (energy_nonneg h hD)
  refine (hb.axis_antitone (by omega) hz).trans ((Energy.infrared h i j (by omega)).trans ?_)
  exact div_le_div_of_nonneg_right (div_le_self (by norm_num) (by exact_mod_cast N.pos))
    (Nat.cast_nonneg D)

/-- The two pairings of a table with one Laplacian on each side of the plane. -/
theorem pairings_le (hD : 2 ≤ D) (hf : mass f ≤ A) (hf' : mass f' ≤ A) (hq : mass q ≤ B)
    (hq' : mass q' ≤ B) (hE : |two i j ν q q'| ≤ E)
    (h1 : ∀ x ∈ f.support, ∀ y ∈ f'.support, D ≤ rad (y - x))
    (h2 : ∀ x ∈ f.support, ∀ y ∈ q'.support, D ≤ rad (y - x))
    (h3 : ∀ x ∈ f'.support, ∀ y ∈ q.support, D ≤ rad (y - x)) :
    |two i j ν (scalarLaplace f) (scalarLaplace f') * two i j ν q q' +
      two i j ν (scalarLaplace f) q' * two i j ν q (scalarLaplace f')| ≤
      A ^ 2 * (E + B ^ 2 * (750 / D)) * lap (lap (charge i j 1 ν)) (axis D) := by
  have hA := (mass_nonneg f).trans hf
  have hB := (mass_nonneg q).trans hq
  have hK := energy_nonneg (i := i) (j := j) h hD
  set K := lap (lap (charge i j 1 ν)) (axis D)
  have e1 := two_twice h hij f f' fun x hx y hy => energy_far h hD (h1 x hx y hy)
  have e2 := two_once h hij f q' fun x hx y hy => root_le h hD (h2 x hx y hy)
  have e3 := two_once h hij f' q fun x hx y hy => root_le h hD (h3 x hx y hy)
  rw [two_comm (Current.signed h).2.1 hij] at e3
  have hr : 0 ≤ √(K * (750 / D)) := Real.sqrt_nonneg _
  have hr2 : √(K * (750 / D)) * √(K * (750 / D)) = K * (750 / D) :=
    Real.mul_self_sqrt (by positivity)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc _ ≤ A * A * K * E + A * B * √(K * (750 / D)) * (A * B * √(K * (750 / D))) := by
        refine add_le_add (mul_le_mul (e1.trans ?_) hE (abs_nonneg _) (by positivity))
          (mul_le_mul (e2.trans ?_) (e3.trans ?_) (abs_nonneg _) (by positivity))
        · gcongr
          exact mass_nonneg _
        · gcongr
          exact mass_nonneg _
        · gcongr
          exact mass_nonneg _
    _ = A * A * K * E + A * B * (A * B) * (√(K * (750 / D)) * √(K * (750 / D))) := by ring
    _ = _ := by rw [hr2]; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle
end
