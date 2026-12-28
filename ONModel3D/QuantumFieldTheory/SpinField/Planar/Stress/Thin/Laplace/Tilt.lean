module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Limit

/-! # Convergence of one and two positive Laplace transforms -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace

open MeasureTheory

open Critical Filter QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 1}
  {C ε M : ℝ} {x : Point 2} {f g : RealTest}

variable {s q : ℕ → ℕ}

/-- For a nonnegative observation the original exponential moments
converge, since twice the intensity still obeys the lattice bound. -/
theorem exp_tendsto (h : Law.Control ν C) (hs : ∀ n, 1 ≤ s n)
    (hq : Tendsto q atTop atTop) (hl : Law.Limit ν s q μ) (hf : HasCompactSupport ⇑f)
    (hp : ∀ y, 0 ≤ f y) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => ∫ σ, Real.exp (t * Law.reading ν (s n) (q n) f σ) ∂ν.toMeasure)
      atTop (𝓝 (∫ ω, Real.exp (t * ω (componentTest 0 f)) ∂μ.toMeasure)) := by
  obtain ⟨ε, M, hb⟩ := testBound_of_compact hf
  have hx := reading_bounded h hs q f
  have hw := weak_scale hx (Law.measurable_eval f) (hl.weak _) t
  refine (weak_exp (C := Real.exp (rate C * ε^5 * (2*t*M)^2))
    (fun n => (hx n).const_mul t) (measurable_const.mul (Law.measurable_eval f)) hw ?_).2
  filter_upwards [hb.large hq] with n hn
  simp only [reading_eq, ← mul_assoc]
  exact (h.bounds _ (hs n)).exp_mul_le (hb.weights hn.1 hn.2 hp) (mul_nonneg zero_le_two ht)

private theorem read_add {s q : ℕ} {u v : ℝ} (σ : SpinConfiguration 2) :
    Law.reading ν s q (u • f + v • g) σ =
      u * Law.reading ν s q f σ + v * Law.reading ν s q g σ := by
  simp only [Law.reading, read, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Law.weight, add_apply, smul_apply, smul_eq_mul]
  ring

theorem mixed_tendsto (h : Law.Control ν C) (hs : ∀ n, 1 ≤ s n)
    (hq : Tendsto q atTop atTop) (hl : Law.Limit ν s q μ)
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g)
    (hp : ∀ y, 0 ≤ f y) (hr : ∀ y, 0 ≤ g y) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Tendsto (fun n => ∫ σ, Real.exp (u * Law.reading ν (s n) (q n) f σ +
      v * Law.reading ν (s n) (q n) g σ) ∂ν.toMeasure) atTop
        (𝓝 (∫ ω, Real.exp (u * ω (componentTest 0 f) + v * ω (componentTest 0 g)) ∂μ.toMeasure)) := by
  have ha : HasCompactSupport ⇑(u • f + v • g) :=
    (hf.smul_left (f := fun _ => u)).add (hg.smul_left (f := fun _ => v))
  have ha' (x) : 0 ≤ (u • f + v • g) x :=
    add_nonneg (mul_nonneg hu (hp _)) (mul_nonneg hv (hr _))
  have he : componentTest (N := 1) 0 (u • f + v • g) =
      u • componentTest 0 f + v • componentTest 0 g := by
    rw [componentTest, map_add, map_smul, map_smul]
    rfl
  simpa only [one_mul, read_add, he, map_add, map_smul, smul_eq_mul] using
    exp_tendsto h hs hq hl ha ha' zero_le_one


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace
end
