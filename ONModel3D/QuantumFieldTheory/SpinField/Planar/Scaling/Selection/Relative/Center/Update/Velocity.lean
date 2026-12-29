module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Update.PowerDerivative

/-! The true exponential differentiates into a measured insertion times the same density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MvPowerSeries Letter.Center Reference.Action Reference.Action.Series
open scoped Nat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Estimates hk) (h : ℝ → (ι →₀ ℕ) → regular hk)

theorem factorial_velocity (h₀ : ∀ t, h t 0 = 0)
    (hr : ∀ d, Radial d.degree (fun t => h t d)) (d : ι →₀ ℕ) (t : ℝ) :
    velocity (fun s => (boltzmann e (h s) (h₀ s)).entry d) t =
      ∑ n ∈ range (d.degree+1), ((n.factorial:ℝ)⁻¹) • firstPower e h n d t := by
  simp_rw [entry_rows e h h₀ d (d.degree+1) (Nat.le_succ _)]
  let p := fun (n : ℕ) s => ((n.factorial:ℝ)⁻¹) • Series.term d (repeatedPower e h n s)
  have hp (n) : Radial d.degree (p n) :=
    (repeated_radial e h hr n d).map (((n.factorial:ℝ)⁻¹) • LinearMap.id)
  rw [Radial.velocity_sum _ (u := p) (fun n _ => hp n),sum_range_succ']
  have hzero : velocity (p 0) t = 0 := by
    unfold p
    simp_rw [repeated_zero]
    exact velocity_const _ _
  rw [hzero,add_zero]
  refine sum_congr rfl fun n _ => ?_
  have ht := (repeated_radial e h hr (n+1) d).velocity_map
    ((((n+1).factorial:ℝ)⁻¹) • LinearMap.id) t
  change velocity (p (n+1)) t = ((↑(n+1).factorial:ℝ)⁻¹) •
    velocity (fun s => Series.term d (repeatedPower e h (n+1) s)) t at ht
  rw [ht,power_velocity e h hr,smul_smul,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
    mul_inv_rev,mul_assoc,inv_mul_cancel₀
      (by positivity : (n:ℝ)+1 ≠ 0),mul_one]

theorem boltzmann_velocity (h₀ : ∀ t, h t 0 = 0)
    (hr : ∀ d, Radial d.degree (fun t => h t d)) (d : ι →₀ ℕ) (t : ℝ) :
    velocity (fun s => (boltzmann e (h s) (h₀ s)).entry d) t =
      ∑ a ∈ antidiagonal d, times (velocity (fun s => h s a.1) t)
        ((boltzmann e (h t) (h₀ t)).entry a.2) := by
  rw [factorial_velocity e h h₀ hr]
  simp only [firstPower,smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  have hl : a.2.degree ≤ d.degree := by
    rw [← mem_antidiagonal.mp ha,map_add]
    exact Nat.le_add_left _ _
  rw [entry_rows e h h₀ _ _ hl]
  change _ = multiply (velocity (fun s => h s a.1) t) _
  rw [map_sum]
  exact sum_congr rfl fun _ _ => (map_smul (multiply (velocity (fun s => h s a.1) t)) _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
