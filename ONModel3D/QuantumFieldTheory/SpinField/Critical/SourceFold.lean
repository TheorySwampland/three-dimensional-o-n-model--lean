module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Moment

/-! Fold a finite lattice source onto a periodic quotient, adding
coefficients at coincident images. A single pair of charge directions
yields the real pressure inequality for every signed component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T]
  {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

def foldSource [DecidableEq T] (π : Site →+ T) (S : Finset Site) (c : Site → ℝ) (x : T) : ℝ :=
  ∑ y ∈ S with π y = x, c y

omit [Fintype T] in
theorem foldSource_nonneg [DecidableEq T] (π : Site →+ T) {S : Finset Site}
    {c : Site → ℝ} (hc : ∀ x ∈ S, 0 ≤ c x) : 0 ≤ foldSource π S c :=
  fun _ => Finset.sum_nonneg fun x hx => hc x (Finset.mem_filter.mp hx).1

theorem sum_foldSource [DecidableEq T] {X : Type} [AddCommMonoid X] [Module ℝ X]
    (π : Site →+ T) (S : Finset Site) (c : Site → ℝ) (f : T → X) :
    ∑ x, foldSource π S c x • f x = ∑ y ∈ S, c y • f (π y) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.univ) (g := π)
    (fun _ _ => Finset.mem_univ _) (fun y => c y • f (π y))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [foldSource,Finset.sum_smul]
  exact Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]

theorem axisSum_foldSource [DecidableEq T] (π : Site →+ T) (S : Finset Site)
    (c : Site → ℝ) (i : Fin N) (η : T → Spin N) :
    Charge.axisSum i (foldSource π S c) η = weightedSpin S c (extendPeriod π η) i := by
  rw [weightedSpin_apply]
  exact sum_foldSource π S c (fun x => (η x).val i)

theorem period_exp_of_pair {ρ : ProbabilityMeasure (T → Spin N)}
    (h : Charge.HasPairBound ρ i j) (π : Site →+ T) (S : Finset Site) (c : Site → ℝ)
    (hc : ∀ x ∈ S, 0 ≤ c x) :
    (∫ η, Real.exp (weightedSpin S c η i) ∂(periodLaw π ρ).toMeasure) ≤
      Real.exp ((∫ η, weightedSpin S c η i ^ 2 ∂(periodLaw π ρ).toMeasure) / 2) := by
  classical
  have hx := continuous_weightedSpin_apply N S c i
  have he := h.real_exp (foldSource π S c) (foldSource_nonneg π hc)
  rw [← Charge.integral_axisSum_mul] at he
  change (∫ η, Real.exp (Charge.axisSum i (foldSource π S c) η) ∂ρ.toMeasure) ≤ _ at he
  simp only [axisSum_foldSource,← sq] at he
  rw [integral_periodLaw π ρ hx.rexp,integral_periodLaw π ρ
    (show Continuous fun η => weightedSpin S c η i ^ 2 from hx.pow 2)]
  exact he

theorem pressure_of_torus_pair {β : ℝ} (hb : 0 ≤ β) (π : Site →+ T)
    (h : Charge.HasPairBound (torusLaw N β π) i j) :
    HasComponentPressure (torusState N β π) := by
  have hs := symmetric_torus N β π
  have ht := stationary_torusState N β π
  intro k S c
  simp_rw [← weightedSpin_apply]
  refine ((positive_torus N hb π).exp_le_abs k S c).trans ?_
  let d (x) := |c x|
  rw [hs.swap_integral S d k i Real.continuous_exp]
  have he := period_exp_of_pair h π S d (fun _ _ => abs_nonneg _)
  change (∫ η, Real.exp (weightedSpin S d η i) ∂(torusState N β π).toMeasure) ≤
    Real.exp ((∫ η, weightedSpin S d η i ^ 2 ∂(torusState N β π).toMeasure) / 2) at he
  rw [hs.integral_weightedSpin_sq ht,div_div] at he
  simpa only [d,mul_comm (N:ℝ)] using he

theorem pressure_of_dyadic_pair {β : ℕ → ℝ}
    (hb : ∀ᶠ k in atTop, 0 ≤ β k)
    (h : ∀ᶠ k in atTop, Charge.HasPairBound (torusLaw N (β k) (dyadicProjection k)) i j)
    (hv : Tendsto (fun k => torusState N (β k) (dyadicProjection k)) atTop (𝓝 ν)) :
    HasComponentPressure ν := by
  refine componentPressure_of_tendsto hv fun l S c => ?_
  filter_upwards [hb,h] with k hk he
  simpa only [weightedSpin_apply] using pressure_of_torus_pair hk _ he l S c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
