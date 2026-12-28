module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Sum
import Mathlib.Tactic.Ring

/-! # Control of the actual spin trace on a dyadic block -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Shell.Slide (Local upper)
open QFTInfra.LatticeMaximalCorrelation (Normal shift incr shift_shift shift_sub shift_incr)
open scoped Topology

variable {ν : Collision.State} {X Y : Observable} {k l d : ℕ}
open Difference (step)

variable (T : ℕ → Stencil) (R : ℕ → ℕ)

def sample (d : ℕ) := column (T (index d)) (R (index d)) d

theorem sample_ready (d : ℕ) : Ready (sample T R d) := column_ready _ _ _

def mirrors (ν : Collision.State) (j : ℕ) := (T j).mirror ν (R j)

variable {T R} {W : ℕ → Column}

/-- Spatially solenoidal corrections disappear from the scalar reading. -/
structure Represents (T : ℕ → Stencil) (R : ℕ → ℕ) (W : ℕ → Column) : Prop where
  ready : ∀ d, 0 < d → Ready (W d)
  agree : ∀ d, 0 < d → divergence (sample T R d) = divergence (W d)

theorem represents (T : ℕ → Stencil) (R : ℕ → ℕ) :
    Represents T R (sample T R) :=
  ⟨fun _ _ => sample_ready _ _ _,fun _ _ => rfl⟩

theorem Represents.subtract (h : Represents T R W) {V : ℕ → Column}
    (hv : ∀ d, 0 < d → Ready (V d)) (hz : ∀ d, 0 < d → divergence (V d) = 0) :
    Represents T R (W - V) := by
  refine ⟨fun d hd i => (h.ready d hd i).sub (hv d hd i),?_⟩
  intro d hd
  rw [Pi.sub_apply,divergence_sub,hz d hd,sub_zero,h.agree d hd]

theorem Represents.read (h : Represents T R W) (hν : IsFreeBoundaryState betaChi ν)
    (hd : 0 < d) :
    Mirror.reading (mirrors T R ν) (index d) ≤ 108 * expense ν d (W d) :=
  column_le hν _ _ hd (h.ready d hd) (h.agree d hd)

/-- A sum of actual lattice covariances is bounded by a single initial
column norm and signed discrepancies of adjacent positive-distance readings. -/
theorem Represents.sum (h : Represents T R W) (hν : IsFreeBoundaryState betaChi ν) (L n : ℕ) :
    (∑ i ∈ Finset.range L, Mirror.reading (mirrors T R ν) (multiple (index (2^i)) n)) ≤
      432 * energy ν (n+1) (W (n+1)) + 864 * bill ν W L n := by
  have h₀ (i : ℕ) : Mirror.reading (mirrors T R ν) (multiple (index (2^i)) n) ≤
      108 * expense ν (2^i * (n+1)) (W (2^i * (n+1))) := by
    rw [index_multiple _ (by positivity)]
    exact h.read hν (by positivity)
  refine (Finset.sum_le_sum fun i (_ : i ∈ Finset.range L) => h₀ i).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (expense_sum hν h.ready L n) (by norm_num : (0:ℝ) ≤ 108)).trans
    (le_of_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
