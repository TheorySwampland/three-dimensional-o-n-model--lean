module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Update.Radial

/-! Differentiate the true tensor powers before applying the finite factorial sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MvPowerSeries Letter.Center Reference.Action Reference.Action.Series

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Estimates hk) (h : ℝ → (ι →₀ ℕ) → regular hk)

def firstPower (n : ℕ) (d : ι →₀ ℕ) (t : ℝ) :=
  ∑ a ∈ antidiagonal d, times (velocity (fun s => h s a.1) t)
    (Series.term a.2 (repeatedPower e h n t))

theorem radial_term (hr : ∀ d, Radial d.degree (fun t => h t d))
    (n : ℕ) (d : ι →₀ ℕ) (a : (ι →₀ ℕ) × (ι →₀ ℕ)) (ha : a ∈ antidiagonal d) :
    Radial d.degree (fun s => times (h s a.1) (Series.term a.2 (repeatedPower e h n s))) := by
  rw [← mem_antidiagonal.mp ha,map_add]
  exact (hr _).times (repeated_radial e h hr n _)

theorem power_rule (hr : ∀ d, Radial d.degree (fun t => h t d))
    (n : ℕ) (d : ι →₀ ℕ) (t : ℝ) :
    velocity (fun s => Series.term d (repeatedPower e h (n+1) s)) t =
      firstPower e h n d t + ∑ a ∈ antidiagonal d, times (h t a.1)
        (velocity (fun s => Series.term a.2 (repeatedPower e h n s)) t) := by
  let z := fun a : (ι →₀ ℕ) × (ι →₀ ℕ) => fun s =>
    times (h s a.1) (Series.term a.2 (repeatedPower e h n s))
  simp_rw [repeated_next]
  rw [Radial.velocity_sum (antidiagonal d) (u := z) (radial_term e h hr n d) t,
    firstPower,← sum_add_distrib]
  exact sum_congr rfl fun a _ => (hr a.1).velocity_times (repeated_radial e h hr n a.2) t

theorem first_next (n : ℕ) (d : ι →₀ ℕ) (t : ℝ) :
    (∑ a ∈ antidiagonal d, times (h t a.1) (firstPower e h n a.2 t)) =
      firstPower e h (n+1) d t := by
  have he := (generator_commute (h t) (fun c => velocity (fun s => h s c) t)).eq
  have ht := congrArg (fun P => Series.term d (operate P (repeatedPower e h n t))) he
  rw [operate_mul,operate_mul] at ht
  simp only [operate,lift_term] at ht
  simp only [firstPower,repeated_next]
  exact ht

theorem power_velocity (hr : ∀ d, Radial d.degree (fun t => h t d))
    (n : ℕ) (d : ι →₀ ℕ) (t : ℝ) :
    velocity (fun s => Series.term d (repeatedPower e h (n+1) s)) t =
      (n+1:ℝ) • firstPower e h n d t := by
  induction n generalizing d with
  | zero =>
    rw [power_rule e h hr]
    simp only [repeated_zero,velocity_const]
    have hu (g : regular hk) : times g 0 = 0 := map_zero (multiply g)
    simp only [hu,sum_const_zero,add_zero,Nat.cast_zero,zero_add,one_smul]
  | succ n ih =>
    rw [power_rule e h hr]
    simp_rw [ih]
    have hu (f g : regular hk) (r : ℝ) : times f (r • g) = r • times f g :=
      map_smul (multiply f) _ _
    simp_rw [hu,← smul_sum,first_next]
    rw [Nat.cast_succ,add_comm]
    conv_rhs => rw [add_smul,one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
