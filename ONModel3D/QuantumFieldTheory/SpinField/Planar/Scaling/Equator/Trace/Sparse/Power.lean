module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Tail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Arbitrarily weak powers suffice across dyadic refinements -/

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

variable {q B : ℝ} {u : ℕ → ℕ} {F : ℕ → Observable}

private theorem half_step (hq : 0 < q) (hB : 0 ≤ B) {n : ℕ} (hn : 2 ≤ n) :
    B / (n:ℝ)^q ≤ B / (2^q-1) / ((n/2:ℕ):ℝ)^q - B / (2^q-1) / (n:ℝ)^q := by
  have hm : 0 < (n / 2 : ℕ) := by omega
  have hp : 0 < (2:ℝ)^q - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hq)
  have ht : 0 < (n:ℝ)^q :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  have hs : 0 < ((n / 2:ℕ):ℝ)^q :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _
  have h : (2:ℝ)^q * ((n/2:ℕ):ℝ)^q ≤ (n:ℝ)^q := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast (show 2*(n/2) ≤ n by omega)) hq.le
  rw [le_sub_iff_add_le]
  calc
    _ = B / (2^q-1) * (2:ℝ)^q / (n:ℝ)^q := by field_simp; ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ ht hs,mul_assoc]
      exact mul_le_mul_of_nonneg_left h (div_nonneg hB hp.le)

theorem Refinement.of_power (hq : 0 < q) (hB : 0 ≤ B) (hu : Monotone u)
    (h : ∀ᶠ n in atTop, Adjustment ν (u n) (F n - F (n/2)) (B / (n:ℝ)^q)) :
    Refinement ν u F := by
  have hp : 0 < (2:ℝ)^q - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hq)
  refine ⟨fun n => n/2,fun n => B / (2^q-1) / (n:ℝ)^q,?_,?_,?_⟩
  · refine tendsto_atTop.2 fun d => ?_
    filter_upwards [eventually_ge_atTop (2*d)] with n hn
    omega
  · exact tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hq).comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 2,h] with n hn he
  exact ⟨by omega,hu (Nat.div_le_self _ _),div_nonneg (div_nonneg hB hp.le)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _),he.weaken (half_step hq hB hn)⟩

theorem stride_mono : Monotone stride := fun _ _ h =>
  Nat.div_le_div_right (Nat.add_le_add_right h _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
