module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReflectShift

/-! Whole-plane reflection at a periodic limit, allowing all observables
of the two fixed layers on the way to the infinite system. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem Mirror.torusState_nonneg {T : Type} [AddCommGroup T] [Fintype T]
    (m : Mirror T) (p : Site →+ T) (β : ℝ) {θ : Site → Site}
    (hs : m.Splits (torusEnergy (N := N) p)) (he : ∀ x, p (θ x) = m.flip (p x))
    {A : Set Site} (ha : ∀ x ∈ A, m.flip (p x) ∉ m.side)
    (F : SpinConfiguration N → ℝ) (hc : Continuous F) (hd : DependsOn F A) :
    0 ≤ ∫ σ, F σ * F (σ ∘ θ) ∂(torusState N β p).toMeasure := by
  have hr : Continuous fun σ : SpinConfiguration N => σ ∘ θ :=
    continuous_pi fun x => continuous_apply (θ x)
  have hg : Continuous fun σ => F σ * F (σ ∘ θ) := hc.mul (hc.comp hr)
  have hf : m.ReadsHalf (F ∘ extendPeriod p) := by
    intro η ζ h
    exact hd (fun x hx => h (p x) (ha x hx))
  have heq (η : PeriodicConfig N T) :
      F (extendPeriod p η) * F (extendPeriod p η ∘ θ) =
      F (extendPeriod p (η ∘ m.flip)) * F (extendPeriod p η) := by
    rw [mul_comm, show extendPeriod p η ∘ θ = extendPeriod p (η ∘ m.flip) from
      funext fun x => congrArg η (he x)]
  rw [torusState, integral_periodLaw p _ hg]
  simp only [heq]
  exact m.integral_torusLaw_nonneg p β hs hf (hc.comp (continuous_extendPeriod N p))

/-- For fixed nonnegative height the representative eventually belongs to
the lower half, including the zero layer. -/
theorem eventually_height_lt {x : ℤ} (hx : 0 ≤ x) :
    ∀ᶠ k : ℕ in atTop, (x : ZMod (2^(k+2))).val < 2^(k+1) := by
  filter_upwards [eventually_ge_atTop x.toNat] with k hk
  have hl : x.toNat < 2^(k+1) := lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
  have hn : 2^(k+2) = 2^(k+1)*2 := pow_succ 2 (k+1)
  rw [← Int.toNat_of_nonneg hx, Int.cast_natCast, ZMod.val_natCast_of_lt (by omega)]
  exact hl

theorem project_axis (k : ℕ) (i : Fin 3) (x : Site) :
    dyadicProjection k (axisReflection i 0 x) =
      (axisMirror k i).flip (dyadicProjection k x) := by
  funext j
  change _ = axisFlip k i (dyadicProjection k x) j
  rw [axisFlip_apply]
  by_cases h : j = i <;> simp [dyadicProjection,axisReflection,h]

theorem wholePlane_of_dyadic {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {t : ℕ → ℝ}
    (hu : Tendsto (fun k => torusState N (t k) (dyadicProjection (φ k))) atTop (𝓝 ν))
    (i : Fin 3) : ContinuousReflection ν {x | 0 ≤ x i} (axisReflection i 0) := by
  apply continuousReflection_of_tendsto hu
  intro A hA hH F hc hd
  have hh : ∀ᶠ k : ℕ in atTop, ∀ x ∈ A, (axisMirror k i).flip (dyadicProjection k x) ∉
      (axisMirror k i).side := by
    apply (eventually_all_finite hA).mpr
    intro x hx
    filter_upwards [eventually_height_lt (x := x i) (hH hx)] with k hk
    exact mt (axisFlip_mem k i (dyadicProjection k x)).mp (not_lt_of_ge hk.le)
  filter_upwards [hφ.eventually hh] with k hk
  exact (axisMirror (φ k) i).torusState_nonneg (dyadicProjection (φ k)) (t k)
    (axis_splits (φ k) i N) (project_axis (φ k) i) hk F hc hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
