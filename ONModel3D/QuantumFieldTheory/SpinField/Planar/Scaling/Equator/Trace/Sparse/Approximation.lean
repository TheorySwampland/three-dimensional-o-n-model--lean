module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Combination
import Mathlib.Tactic.Linarith

/-! # Finite approximation after positive time displacement -/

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

variable {u : ℕ → ℕ} {U : ℕ → Observable}

/-- A uniform approximation by a finite set of local observables.
Each approximation may mix arbitrarily many distinct translates.
The residual is measured only after a positive time displacement. -/
def Approximated (ν : Collision.State) (u : ℕ → ℕ) (U : ℕ → Observable) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (S : Finset Observable) (C : ℝ),
    (∀ F ∈ S, Localized F) ∧ 0 < C ∧ ∀ᶠ n in atTop,
      ∃ (m : ℕ) (a : Fin m → ℝ) (z : Fin m → Site) (F : Fin m → Observable),
        (∀ j, F j ∈ S) ∧ (∀ j, 0 ≤ z j 0) ∧ (∑ j, |a j|) ≤ C ∧
          size ν (gap (u n)) (U n - combination a z F) ≤ ε

theorem Approximated.slope_zero (h : Approximated ν u U)
    (hν : IsFreeBoundaryState betaChi ν) (hu : Tendsto u atTop atTop)
    (hU : ∀ᶠ n in atTop, Localized (U n)) (i : Fin 3) :
    Tendsto (fun n => slope ν (u n) i (U n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨S,C,hS,hC,hm⟩ := h (ε/3) (by positivity)
  have ht : ∀ᶠ n in atTop, ∀ F ∈ S, slope ν (u n) i F ≤ (ε/3) / C :=
    (eventually_all_finset S).mpr fun F hF =>
      ((Sparse.slope_zero hν (hS F hF) i).comp hu).eventually_le_const (by positivity)
  filter_upwards [ht,hm,hu.eventually (eventually_gt_atTop 0),hU] with n hn hmn hd hl
  obtain ⟨m,a,z,F,hF,hz,ha,hq⟩ := hmn
  have hf (j) := hS (F j) (hF j)
  have hs : slope ν (u n) i (combination a z F) ≤ ε/3 := by
    refine (slope_combination hν hf hz _ _ _).trans ((Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hn _ (hF j)) (abs_nonneg _)).trans ?_)
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ ε/3/C)).trans_eq
      (mul_div_cancel₀ _ hC.ne')
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (slope_nonneg ..)]
  exact (slope_sub hν hl (combination_local hf hz a) i hd).trans_lt
    ((add_le_add hq hs).trans_lt (by linarith))

theorem Approximated.fixed (ν : Collision.State) (u : ℕ → ℕ) (hx : Localized X)
    {a : ℕ → ℝ} {C : ℝ} (hc : 0 < C) (ha : ∀ᶠ n in atTop, |a n| ≤ C) :
    Approximated ν u (fun n => a n • X) := by
  classical
  intro ε hε
  refine ⟨{X},C,by simpa,hc,?_⟩
  filter_upwards [ha] with n hn
  refine ⟨1,fun _ => a n,fun _ => 0,fun _ => X,by simp,by simp,by simpa,?_⟩
  simpa [combination,size_zero] using hε.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
