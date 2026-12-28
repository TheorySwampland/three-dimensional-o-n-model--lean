module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Normal
import Mathlib.Tactic.Linarith

/-! # Gradient in the centered reflection seminorm -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Shell.Slide (Local upper)
open QFTInfra.LatticeMaximalCorrelation (Normal shift incr shift_shift shift_sub shift_incr)
open scoped Topology

variable {ν : Collision.State} {X Y : Observable} {k l d : ℕ}
open Stress.Fixed.Shell.Slide (pair ratioCost ratioCost_pos)
open Stress.Fixed.Construction.Transfer (invariant)

/-- Reserve an integer number of layers per unit of stride. -/
def gap (d : ℕ) := ratioCost * d

theorem gap_double (d : ℕ) : gap (2*d) = 2*gap d := Nat.mul_left_comm ..

theorem gap_ge (d : ℕ) : d ≤ gap d :=
  Nat.le_mul_of_pos_left d ratioCost_pos

def center (ν : Collision.State) (X : Observable) : Observable :=
  fun σ => X σ - ∫ τ, X τ ∂ν.toMeasure

theorem Localized.centered (hx : Localized X) (ν : Collision.State) : Localized (center ν X) := by
  let c := ∫ τ, X τ ∂ν.toMeasure
  have hc : Localized (fun _ => c) :=
    ⟨IsBoundedObservable.of_continuous continuous_const,∅,Set.finite_empty,
      Set.empty_subset _,fun _ _ _ => rfl⟩
  exact hx.sub hc

variable (hν : IsFreeBoundaryState betaChi ν)
include hν

theorem center_pair (hx : Localized X) (k : ℕ) :
    size ν k X ^ 2 = pair ν 0 (-(k:ℤ)) (center ν X) (center ν X) := by
  rw [size_sq hν hx,cross_self,show 0 - ↑(2*k:ℕ) = 2 * (-(k:ℤ)) by omega,
    Normal.reflectedCov,ProbabilityTheory.covariance]
  have hθ := axis.mirror_preserving (Threshold.reflected hν).1 (2 * (-(k:ℤ)))
  have he : (∫ σ, axis.reflect (2 * (-(k:ℤ))) X σ ∂ν.toMeasure) =
      ∫ σ, X σ ∂ν.toMeasure := invariant hθ hx.1.1
  rw [he]
  rfl

theorem center_incr (hx : Localized X) (u : Site) :
    center ν (incr u X) = incr u (center ν X) := by
  have hi : Integrable (shift u X) ν.toMeasure := ((hx.mem ν).comp_measurePreserving
    ((Threshold.reflected hν).1.stationary u)).integrable (by norm_num)
  have hs : (∫ σ, shift u X σ ∂ν.toMeasure) = ∫ σ, X σ ∂ν.toMeasure :=
    invariant ((Threshold.reflected hν).1.stationary u) hx.1.1
  funext σ
  rw [center,show (∫ τ, incr u X τ ∂ν.toMeasure) = 0 by
    simp only [incr,Pi.sub_apply]
    rw [integral_sub hi ((hx.mem ν).integrable (by norm_num)),hs,sub_self]]
  change _ = (shift u X σ - _) - (X σ - _)
  simp only [incr,Pi.sub_apply,sub_zero,sub_sub_sub_cancel_right]

theorem spatial (hx : Localized X) {i : Fin 3} (hi : 0 ≠ i) (hd : 0 < d) :
    (d:ℝ) * size ν (2 * gap d) (incr (Difference.step i) X) ≤ size ν (gap d) X := by
  have hy : Local (upper 0 (-(gap d:ℤ))) (center ν X) := by
    apply Local.mono (hx.centered ν)
    intro x h
    exact le_trans (by omega : -(gap d:ℤ) ≤ 0) h
  have h := Stress.Fixed.Shell.Slide.gradient (Threshold.reflected hν).1 hi hy
    Nat.zero_lt_one hd (le_refl (gap d))
  rw [Nat.cast_one,Nat.cast_one,show -(gap d:ℤ) - gap d = -(↑(2*gap d:ℕ):ℤ) by omega] at h
  have hc : 1 / (16*d:ℝ) ≤ 1 / (d:ℝ) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith [(Nat.cast_nonneg (α := ℝ) d)]
  rw [mul_comm,← le_div_iff₀ (by positivity),← one_div_mul_eq_div]
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (size_nonneg ..))
  rw [mul_pow,center_pair hν (hx.step i),center_incr hν hx]
  have h' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc 2)
    (sq_nonneg (size ν (gap d) X))
  rw [center_pair hν hx] at h' ⊢
  exact h.trans h'

theorem gradient (hx : Localized X) (i : Fin 3) (hd : 0 < d) :
    (d:ℝ) * size ν (2 * gap d) (incr (Difference.step i) X) ≤ size ν (gap d) X := by
  by_cases hi : 0 = i
  · subst i
    have h : (d:ℝ) ≤ gap d := by exact_mod_cast gap_ge d
    exact (mul_le_mul_of_nonneg_right (h.trans (le_add_of_nonneg_right zero_le_one))
      (size_nonneg ..)).trans (normal hν hx (gap d))
  exact spatial hν hx hi hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
