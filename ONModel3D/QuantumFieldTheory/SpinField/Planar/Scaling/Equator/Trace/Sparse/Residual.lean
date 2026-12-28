module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Match
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp

/-! # Prediction errors suffice on a sparse sequence of block lengths -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Shell.Slide (Local upper)
open QFTInfra.LatticeMaximalCorrelation (Normal shift incr shift_shift shift_sub shift_incr)
open scoped Topology

variable {ν : Collision.State} {X Y : Observable} {k l d : ℕ}
open ProbabilityTheory
open StatisticalMechanics hiding shift
open Stress.Fixed (gibbsAverage)
open Stress.Fixed.Shell.Slide (bounded_flip)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
variable {Λ : Finset Site}

variable {T : ℕ → Stencil} {R : ℕ → ℕ} {W : ℕ → Column} {e : Experiment ν}
    {A : ℕ → Finset Site} {C : ℝ}

/-- The variance left after resampling the difference of the two
translated columns, with the actual exterior spins fixed. -/
def error (ν : Collision.State) (A : ℕ → Finset Site) (W : ℕ → Column) (d : ℕ) : ℝ :=
  price ν (A (2*d)) (W (2*d) - W d)

def residual (ν : Collision.State) (A : ℕ → Finset Site) (W : ℕ → Column)
    (L n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range L, error ν A W (2^i * (n+1))

theorem residual_of_limit
    (h : Tendsto (error ν A W) atTop (𝓝 0)) (η : ℝ) (hη : 0 < η) (L : ℕ) :
    ∀ᶠ n in atTop, residual ν A W L n ≤ η*L := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually_le_const hη)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hs (i : ℕ) : error ν A W (2^i * (n+1)) ≤ η :=
    hN _ ((show N ≤ n+1 by omega).trans (Nat.le_mul_of_pos_left _ (by positivity)))
  simpa only [residual,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm (L:ℝ)] using
    Finset.sum_le_sum (s := Finset.range L) (fun i _ => hs i)

theorem bill_sq (h : Represents T R W) (hν : IsFreeBoundaryState betaChi ν)
    (hA : ∀ᶠ d in atTop, Interior (A d) (gap d) ∧ price ν (A d) (W d) ≤ C) (L : ℕ) :
    ∀ᶠ n in atTop, bill ν W L n ^ 2 ≤ L * (residual ν A W L n * C) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hA
  filter_upwards [eventually_ge_atTop N] with n hn
  have hs (i : ℕ) : rate ν W (2^i * (n+1)) ^ 2 ≤
      error ν A W (2^i * (n+1)) * C := by
    let d := 2^i * (n+1)
    have hm : n+1 ≤ d := Nat.le_mul_of_pos_left _ (by positivity)
    obtain ⟨ha,hp⟩ := hN (2*d) (by omega)
    exact (defect_price hν (h.ready d (by omega)) (h.ready (2*d) (by omega)) ha).trans
      (mul_le_mul_of_nonneg_left hp (price_nonneg ..))
  have hb := sq_sum_le_card_mul_sum_sq (s := Finset.range L)
    (f := fun i => rate ν W (2^i * (n+1)))
  rw [Finset.card_range] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg L))
  rw [residual,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => hs i

theorem Represents.of_predictions (h : Represents T R W)
    (hν : IsFreeBoundaryState betaChi ν) (hc : 0 < C)
    (hA : ∀ᶠ d in atTop, Interior (A d) (gap d) ∧ price ν (A d) (W d) ≤ C)
    (he : ∀ η : ℝ, 0 < η → ∀ N : ℕ, ∃ L ≥ N, ∀ᶠ n in atTop, residual ν A W L n ≤ η*L) :
    Budget ν T R := by
  refine ⟨C,fun η hη N => ?_⟩
  obtain ⟨L,hL,hl⟩ := he (η^2 / C) (by positivity) N
  refine ⟨L,hL,?_⟩
  filter_upwards [bill_sq h hν hA L,hl, (tendsto_add_atTop_nat 1).eventually hA]
    with n h₀ h₁ h₂
  refine ⟨W,h,(energy_le hν h₂.1 (h.ready _ (by omega))).trans h₂.2,?_⟩
  apply le_of_sq_le_sq _ (mul_nonneg hη.le (Nat.cast_nonneg _))
  refine h₀.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h₁ hc.le) (Nat.cast_nonneg L)).trans ?_)
  exact le_of_eq (by field_simp)

theorem Represents.sparse_of_predictions (h : Represents T R W)
    (hν : IsFreeBoundaryState betaChi ν) (hm : e.mirror = mirrors T R ν)
    (hc : 0 < C)
    (hA : ∀ᶠ d in atTop, Interior (A d) (gap d) ∧ price ν (A d) (W d) ≤ C)
    (he : Tendsto (error ν A W) atTop (𝓝 0)) : (e.trial hν).Sparse :=
  (h.of_predictions hν hc hA
    fun η hη N => ⟨N,le_rfl,residual_of_limit he η hη N⟩).sparse hν hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
