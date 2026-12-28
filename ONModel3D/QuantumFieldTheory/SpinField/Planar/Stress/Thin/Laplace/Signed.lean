module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Turn

/-! # Signed tests from complementary half-turn observations -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace

open MeasureTheory

open Critical Filter QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 1}
  {C ε M : ℝ} {x : Point 2} {f g : RealTest}

variable {s q : ℕ}

def positiveWeight (q : ℕ) (f : RealTest) (t : ℝ) (i : Site) : ℝ :=
  (q : ℝ) ^ (-(5/2:ℝ)) * max (t * f (Law.point q i)) 0

theorem TestBound.positive (hf : TestBound f x ε M) (hq : 0 < q) (hε : 1 ≤ ε * q) (t : ℝ) :
    Weights (positiveWeight q f t) (active q f) q ε (|t| * M) := by
  refine ⟨hq, hf.window hq hε, fun _ _ => mul_nonneg (by positivity) (le_max_right _ _),
    fun _ _ => mul_le_mul_of_nonneg_left ?_ (by positivity)⟩
  have hm := hf.nonneg
  refine max_le ((le_abs_self _).trans ?_) (by positivity)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hf.norm _) (abs_nonneg _)

def proxy (ν : ProbabilityMeasure (SpinConfiguration 2)) (s q : ℕ) (f : RealTest) (t : ℝ) :
    SpinConfiguration 2 → ℝ :=
  turned (H ν s) (Hπ ν s) (active q f) (positiveWeight q f t) (positiveWeight q f (-t))

theorem proxy_sub (ν : ProbabilityMeasure (SpinConfiguration 2)) (s q : ℕ)
    (f : RealTest) (t : ℝ) (σ : SpinConfiguration 2) :
    proxy ν s q f t σ - t * Law.reading ν s q f σ =
      read (H ν s) (active q f) (positiveWeight q f (-t)) σ +
        read (Hπ ν s) (active q f) (positiveWeight q f (-t)) σ := by
  have he : read (H ν s) (active q f) (positiveWeight q f t) σ -
      read (H ν s) (active q f) (positiveWeight q f (-t)) σ = t * Law.reading ν s q f σ := by
    rw [reading_eq, read, read, read, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← sub_mul, positiveWeight, positiveWeight, ← mul_sub, neg_mul,
      max_zero_sub_max_neg_zero_eq_self, Law.weight]
    ring
  rw [proxy, turned, ← he]
  ring

theorem proxy_exp (h : Law.Control ν C) (hs : 1 ≤ s) (hf : TestBound f x ε M)
    (hq : 0 < q) (hε : 1 ≤ ε * q) (t : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    (∫ σ, Real.exp (u * proxy ν s q f t σ) ∂ν.toMeasure) ≤
      Real.exp (rate C * ε^5 * (2*u*(|t| * M))^2) := by
  have hr := hf.positive hq hε (-t)
  rw [abs_neg] at hr
  exact (h.bounds _ hs).turned_exp (h.turn _ hs) (hf.positive hq hε t) hr hu

theorem proxy_error (h : Law.Control ν C) (hs : 1 ≤ s) (hf : TestBound f x ε M)
    (hq : 0 < q) (hε : 1 ≤ ε * q) (t : ℝ) :
    (∫ σ, (proxy ν s q f t σ - t * Law.reading ν s q f σ)^2 ∂ν.toMeasure) ≤
      C * (26 * 7^4 * ε^4 * (|t| * M)^2 / q) := by
  simp only [proxy_sub]
  simpa only [abs_neg] using (h.bounds _ hs).even_scaled (hf.positive hq hε (-t))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace
end
