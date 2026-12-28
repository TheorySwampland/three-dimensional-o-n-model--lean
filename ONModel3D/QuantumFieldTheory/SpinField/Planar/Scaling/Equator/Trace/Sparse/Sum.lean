module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Divergence
import Mathlib.Tactic.Linarith

/-! # Dyadic sum of reflected derivatives with signed tensor costs -/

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

def energy (ν : Collision.State) (d : ℕ) (U : Column) : ℝ :=
  ∑ i, size ν (gap d) (U i)^2

def defect (ν : Collision.State) (d : ℕ) (U V : Column) : ℝ :=
  ∑ i, fee ν d (U i) (V i)

def saved (ν : Collision.State) (d : ℕ) (U : Column) : ℝ :=
  ∑ i, reserve ν d i (U i)

def expense (ν : Collision.State) (d : ℕ) (U : Column) : ℝ :=
  ∑ i, slope ν d i (U i)^2

theorem saved_le (ν : Collision.State) (d : ℕ) (U : Column) :
    saved ν d U ≤ 4 * energy ν d U := by
  rw [saved,energy,Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => sub_le_self _ (sq_nonneg _)

variable {U V : Column} (hν : IsFreeBoundaryState betaChi ν)
include hν

theorem saved_nonneg (hu : Ready U) (hd : 0 < d) : 0 ≤ saved ν d U :=
  Finset.sum_nonneg fun i _ => reserve_nonneg hν (hu i) i hd

theorem step_le (hu : Ready U) (hv : Ready V) (hd : 0 < d) :
    expense ν d U + saved ν (2*d) V ≤ saved ν d U + 8 * defect ν d U V := by
  rw [expense,saved,saved,defect,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => spend hν (hu i) (hv i) i hd

def rate (ν : Collision.State) (W : ℕ → Column) (d : ℕ) : ℝ :=
  defect ν d (W d) (W (2*d))

def bill (ν : Collision.State) (W : ℕ → Column) (L n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range L, rate ν W (2^i * (n+1))

theorem telescope {W : ℕ → Column} (hw : ∀ d, 0 < d → Ready (W d)) (L n : ℕ) :
    (∑ i ∈ Finset.range L, expense ν (2^i * (n+1)) (W (2^i * (n+1)))) +
        saved ν (2^L * (n+1)) (W (2^L * (n+1))) ≤
      saved ν (n+1) (W (n+1)) + 8 * bill ν W L n := by
  induction L with
  | zero => simp [bill]
  | succ L ih =>
    let k := 2^L * (n+1)
    have h : 0 < k := by unfold k; positivity
    have hs := step_le hν (hw k h) (hw (2*k) (by omega)) h
    rw [Finset.sum_range_succ,pow_succ',mul_assoc 2,
      show bill ν W (L+1) n = bill ν W L n + defect ν k (W k) (W (2*k)) by
        rw [bill,bill,Finset.sum_range_succ]; rfl]
    dsimp [k] at hs
    dsimp only [k]
    linarith only [hs,ih]

theorem expense_sum {W : ℕ → Column} (hw : ∀ d, 0 < d → Ready (W d)) (L n : ℕ) :
    (∑ i ∈ Finset.range L, expense ν (2^i * (n+1)) (W (2^i * (n+1)))) ≤
      4 * energy ν (n+1) (W (n+1)) + 8 * bill ν W L n := by
  have h : 0 < 2^L * (n+1) := by positivity
  exact (le_add_of_nonneg_right (saved_nonneg hν (hw _ h) h)).trans
    ((telescope hν hw L n).trans (add_le_add (saved_le _ _ _) le_rfl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
