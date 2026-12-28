module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Step
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

/-! Telescope a single spatial increment under an integral. The
locations are moved in their prescribed box and the field is held
fixed at every step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing

open MeasureTheory StatisticalMechanics

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : Site → X → ℝ} {u v z : Site} {A : ℝ} {s r : ℕ}

private theorem split (hF : ∀ x, Integrable (F x) μ) (x y z : Site) :
    (∫ a, |F x a - F z a| ∂μ) ≤ (∫ a, |F x a - F y a| ∂μ) +
      ∫ a, |F y a - F z a| ∂μ := by
  have hx : Integrable (fun a => |F x a - F y a|) μ := ((hF x).sub (hF y)).abs
  have hy : Integrable (fun a => |F y a - F z a|) μ := ((hF y).sub (hF z)).abs
  rw [← integral_add hx hy]
  exact integral_mono ((hF x).sub (hF z)).abs (hx.add hy) (fun a => abs_sub_le ..)

theorem one_step
    (h : ∀ i, ∀ x ∈ box (r+s), (∫ a, |F (x + axis i) a - F x a| ∂μ) ≤ A)
    (hz : z ∈ box r) (hu : u ∈ box s) (hv : v ∈ box s) {i : Fin 3}
    (hi : u = v + axis i ∨ v = u + axis i) :
    (∫ a, |F (z+u) a - F (z+v) a| ∂μ) ≤ A := by
  rcases hi with rfl|rfl
  · rw [← add_assoc]
    exact h i _ (shift_mem hz hv)
  rw [← add_assoc]
  simpa only [abs_sub_comm] using h i _ (shift_mem hz hu)

theorem walk (hF : ∀ x, Integrable (F x) μ)
    (h : ∀ i, ∀ x ∈ box (r+s), (∫ a, |F (x + axis i) a - F x a| ∂μ) ≤ A)
    (hz : z ∈ box r) (hu : u ∈ box s) :
    (∫ a, |F (z+u) a - F z a| ∂μ) ≤ (steps u:ℝ) * A := by
  induction hu₀ : steps u using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    by_cases he : u = 0
    · subst u
      rw [← hu₀]
      simp [steps]
    obtain ⟨v,hv,hn,i,hi⟩ := retreat hu he
    have hw := ih (steps v) (by omega) hv rfl
    refine (split hF (z+u) (z+v) z).trans
      ((add_le_add (one_step h hz hu hv hi) hw).trans_eq ?_)
    rw [← hu₀,← hn,Nat.cast_add,Nat.cast_one]
    ring

theorem increment (hF : ∀ x, Integrable (F x) μ)
    (h : ∀ i, ∀ x ∈ box (r+s), (∫ a, |F (x + axis i) a - F x a| ∂μ) ≤ A)
    (hA : 0 ≤ A) (hz : z ∈ box r) (hu : u ∈ box s) :
    (∫ a, |F (z+u) a - F z a| ∂μ) ≤ 3*(s:ℝ)*A :=
  (walk hF h hz hu).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast steps_bound hu) hA)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing
end
