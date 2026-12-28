module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reflected seminorm at positive lattice distance -/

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

def cross (ν : Collision.State) (k : ℕ) (X Y : Observable) : ℝ :=
  axis.pair ν.toMeasure 0 X Y (2*k)

def size (ν : Collision.State) (k : ℕ) (X : Observable) : ℝ :=
  Real.sqrt (cross ν k X X)

theorem size_nonneg (ν : Collision.State) (k : ℕ) (X : Observable) :
    0 ≤ size ν k X := Real.sqrt_nonneg _

theorem size_smul (ν : Collision.State) (k : ℕ) (a : ℝ) (X : Observable) :
    size ν k (a • X) = |a| * size ν k X := by
  have he : cross ν k (a • X) (a • X) = a^2 * cross ν k X X := by
    change covariance (a • X) (a • fun σ => X (σ ∘ axis.mirror (0-↑(2*k:ℕ)))) ν.toMeasure = _
    rw [covariance_smul_left,covariance_smul_right,sq,mul_assoc]
    rfl
  rw [size,he,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq_eq_abs]
  rfl

theorem size_neg (ν : Collision.State) (k : ℕ) (X : Observable) :
    size ν k (-X) = size ν k X := by
  simpa using size_smul ν k (-1) X

theorem size_zero (ν : Collision.State) (k : ℕ) : size ν k 0 = 0 := by
  simpa using size_smul ν k 0 0

variable (hν : IsFreeBoundaryState betaChi ν)
include hν

theorem size_sq (hx : Localized X) (k : ℕ) : size ν k X ^ 2 = cross ν k X X := by
  obtain ⟨U,rfl⟩ := hx.side ν
  exact Real.sq_sqrt (U.nonneg hν _)

theorem size_anti (hx : Localized X) (h : k ≤ l) : size ν l X ≤ size ν k X := by
  obtain ⟨U,rfl⟩ := hx.side ν
  exact Real.sqrt_le_sqrt (axis.pair_antitone (Threshold.reflected hν).1 U.finite
    U.above U.regular (Nat.mul_le_mul_left 2 h))

theorem cross_comm (hx : Localized X) (hy : Localized Y) (k : ℕ) :
    cross ν k X Y = cross ν k Y X :=
  axis.pair_comm (Threshold.reflected hν).1 _ (hx.mem ν) (hy.mem ν) _

theorem abs_cross (hx : Localized X) (hy : Localized Y) (k : ℕ) :
    |cross ν k X Y| ≤ size ν k X * size ν k Y := by
  apply le_of_sq_le_sq _ (mul_nonneg (size_nonneg ..) (size_nonneg ..))
  rw [sq_abs,mul_pow,size_sq hν hx,size_sq hν hy]
  obtain ⟨U,rfl⟩ := hx.side ν
  obtain ⟨V,rfl⟩ := hy.side ν
  exact U.cauchy V hν _

theorem size_sub_sq (hx : Localized X) (hy : Localized Y) (k : ℕ) :
    size ν k (X-Y)^2 = size ν k X^2 + size ν k Y^2 - 2 * cross ν k X Y := by
  rw [size_sq hν (hx.sub hy),size_sq hν hx,size_sq hν hy]
  have he := cross_comm hν hy hx k
  unfold cross at *
  rw [Normal.pair_sub_self _ (Threshold.reflected hν).1 _ (hx.mem ν) (hy.mem ν),he]
  ring

theorem size_sub (hx : Localized X) (hy : Localized Y) (k : ℕ) :
    size ν k (X-Y) ≤ size ν k X + size ν k Y := by
  apply le_of_sq_le_sq _ (add_nonneg (size_nonneg ..) (size_nonneg ..))
  rw [size_sub_sq hν hx hy]
  linarith only [(abs_le.mp (abs_cross hν hx hy k)).1]

theorem size_add (hx : Localized X) (hy : Localized Y) (k : ℕ) :
    size ν k (X+Y) ≤ size ν k X + size ν k Y := by
  simpa only [neg_one_smul,sub_neg_eq_add,size_neg] using size_sub hν hx (hy.smul (-1)) k

theorem size_sum {ι : Type} {s : Finset ι} {f : ι → Observable}
    (hf : ∀ i ∈ s, Localized (f i)) (k : ℕ) :
    size ν k (∑ i ∈ s, f i) ≤ ∑ i ∈ s, size ν k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [size_zero]
  | @insert i s hi ih =>
    have hs (j : ι) (hj : j ∈ s) := hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (size_add hν (hf i (Finset.mem_insert_self _ _)) (Localized.sum hs) k).trans
      (add_le_add le_rfl (ih hs))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
