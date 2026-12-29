module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Update.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.WeightMotion

/-! Radial polynomial degree of every genuine Boltzmann coefficient. -/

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

def repeatedPower (n : ℕ) (t : ℝ) : Series ι (regular hk) :=
  operate ((generator (h t))^n) (Series.embed ⟨_,regular_one e⟩)

theorem repeated_zero (t : ℝ) :
    repeatedPower e h 0 t = Series.embed ⟨_,regular_one e⟩ := by
  rw [repeatedPower,pow_zero,operate_one]

theorem repeated_next (n : ℕ) (d : ι →₀ ℕ) (t : ℝ) :
    Series.term d (repeatedPower e h (n+1) t) = ∑ a ∈ antidiagonal d, times (h t a.1)
      (Series.term a.2 (repeatedPower e h n t)) := by
  rw [repeatedPower,pow_succ',operate_mul,operate,lift_term]
  rfl

variable (hr : ∀ d, Radial d.degree (fun t => h t d))

include hr in
theorem repeated_radial (n : ℕ) (d : ι →₀ ℕ) :
    Radial d.degree (fun t => Series.term d (repeatedPower e h n t)) := by
  induction n generalizing d with
  | zero =>
    simp_rw [repeated_zero]
    exact Radial.const _ _
  | succ n ih =>
    simp_rw [repeated_next]
    refine Radial.sum _ fun a ha => ?_
    exact ((hr a.1).times (ih a.2)).mono (by rw [← map_add,mem_antidiagonal.mp ha])

omit [Fintype ι] in
theorem entry_rows (h₀ : ∀ t, h t 0 = 0) (d : ι →₀ ℕ) (N : ℕ)
    (hd : d.degree ≤ N) (t : ℝ) :
    (boltzmann e (h t) (h₀ t)).entry d =
      ∑ n ∈ range (N+1), ((n.factorial:ℝ)⁻¹) • Series.term d (repeatedPower e h n t) := by
  have ht := jet_action (Series.ofFn (h t)) (Series.embed ⟨_,regular_one e⟩) N d
  rw [operate,lift_embed] at ht
  simp only [term_ofFn] at ht
  rw [← jet_coeff _ (h₀ t) d N hd] at ht
  exact ht

theorem boltzmann_radial (h₀ : ∀ t, h t 0 = 0)
    (hr : ∀ d, Radial d.degree (fun t => h t d)) (d : ι →₀ ℕ) :
    Radial d.degree (fun t => (boltzmann e (h t) (h₀ t)).entry d) := by
  simp_rw [entry_rows e h h₀ d d.degree le_rfl]
  refine Radial.sum _ fun n _ => ?_
  exact (repeated_radial e h hr n d).map (((n.factorial:ℝ)⁻¹) • LinearMap.id)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
