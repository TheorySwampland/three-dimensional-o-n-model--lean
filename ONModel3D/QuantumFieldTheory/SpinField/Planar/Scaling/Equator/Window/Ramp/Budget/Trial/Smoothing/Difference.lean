module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Increment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Control a repeated displacement by the mixed positive unit
differences of the same order. Each change of direction enlarges
the box of starting sites by one displacement radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing

open MeasureTheory StatisticalMechanics

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : Site → X → ℝ} {A : ℝ} {b s r : ℕ} {u z : Site}

theorem mixed_append (L : List (Fin 3)) (i : Fin 3) (f : Site → ℝ) :
    mixed L (fwdDiff (axis i) f) = mixed (L ++ [i]) f := by
  simp [mixed,List.foldr_append]

theorem commutes (v u : Site) (b : ℕ) (f : Site → ℝ) :
    fwdDiff v ((fwdDiff u)^[b] f) = (fwdDiff u)^[b] (fwdDiff v f) := by
  have h : Function.Commute (fwdDiff (G := ℝ) v) (fwdDiff u) := by
    intro g
    ext x
    simp only [fwdDiff,add_right_comm x v u]
    ring
  exact h.iterate_right b f

theorem integrable_iter (hF : ∀ x, Integrable (F x) μ) (u : Site) (n : ℕ) (x : Site) :
    Integrable (fun a => ((fwdDiff u)^[n] (fun z => F z a)) x) μ := by
  induction n generalizing x with
  | zero => exact hF x
  | succ n ih =>
    simp only [Function.iterate_succ_apply', fwdDiff]
    exact (ih (x+u)).sub (ih x)

theorem repeat_bound (hF : ∀ x, Integrable (F x) μ)
    (hA : 0 ≤ A) (hz : z ∈ box r) (hu : u ∈ box s)
    (h : ∀ L, L.length = b → ∀ y ∈ box (r+b*s),
      (∫ a, |mixed L (fun x => F x a) y| ∂μ) ≤ A) :
    (∫ a, |((fwdDiff u)^[b] (fun x => F x a)) z| ∂μ) ≤ (3*(s:ℝ))^b * A := by
  induction b generalizing F r z with
  | zero =>
    rw [pow_zero,one_mul]
    exact h [] rfl z (by simpa using hz)
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    simp only [Function.iterate_succ_apply']
    refine increment (integrable_iter hF u n) ?_ (by positivity) hz hu
    intro i y hy
    have hw := ih (F := fun x a => F (x + axis i) a - F x a)
      (fun x => (hF (x + axis i)).sub (hF x)) hy
    change (∫ a, |fwdDiff (axis i) ((fwdDiff u)^[n] (fun x => F x a)) y| ∂μ) ≤ _
    simp_rw [commutes (axis i) u]
    apply hw
    intro L hL x hx
    change (∫ a, |mixed L (fwdDiff (axis i) (fun x => F x a)) x| ∂μ) ≤ _
    simp_rw [mixed_append]
    exact h (L ++ [i]) (by simp [hL]) x (by
      rw [show r+(n+1)*s = r+s+n*s by ring]
      exact hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing
end
