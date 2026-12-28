module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even
import Mathlib.Tactic.Ring

/-! # A strict gain above power one for spin-rotation-invariant tensor entries -/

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

open Stress.Fixed (prediction prediction_nonneg)
open Prediction (turn turn_support turn_bounded turn_prediction turn_integral)
open Stress.Fixed.Construction.Mesh.Grid (centered)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)

open Stress.Fixed.Construction.Displacement (Invariant evenGain inBox_bounded)
open Prediction (Shrinks)

theorem invariant_gain (hν : IsFreeBoundaryState betaChi ν) :
    ∃ ε C : ℝ, ∃ m : ℕ, 0 < ε ∧ 0 < C ∧ ∀ᶠ r : ℕ in atTop, ∀ k : ℕ, m*r ≤ k →
      ∀ X : Observable, IsBoundedObservable X → DependsOn X (box r : Set Site) →
        Invariant X → size ν k X ≤ C * ((r:ℝ)/k)^ε * ((r:ℝ)/k * prediction (center ν X) r) := by
  obtain ⟨ε,C,he,hC,m,h⟩ := evenGain hν Current.bounded_twist
  refine ⟨ε,C,m,he,hC,?_⟩
  filter_upwards [h] with r hr k hk X hx hs hi
  have ht := turn_bounded 0 hx
  have hc := (inBox_bounded ν ht (turn_support 0 hs)).centered
  have hm : Invariant (centered ν (turn 0 X)) := by
    intro O σ τ hστ
    exact congrArg (· - _) (hi O (σ ∘ Prediction.axis 0) (τ ∘ Prediction.axis 0)
      (fun x => hστ (Prediction.axis 0 x)))
  have hz : (∫ σ, centered ν (turn 0 X) σ ∂ν.toMeasure) = 0 := by
    simp only [centered,integral_sub (ht.integrable ν) (integrable_const _),
      integral_const,probReal_univ,one_smul,sub_self]
  have hu := hr _ hc hm hz k hk
  rw [size_mirror hν hx.1]
  refine hu.trans (le_of_eq ?_)
  rw [turn_center hν hx.1,turn_prediction,Real.rpow_add_of_nonneg (by positivity)
    (by norm_num) he.le,Real.rpow_one]
  ring

theorem invariant_zero (hν : IsFreeBoundaryState betaChi ν)
    {r u : ℕ → ℕ} {Z : ℕ → Observable} {M : ℝ}
    (hr : Tendsto r atTop atTop) (hu : Shrinks r u)
    (hZ : ∀ᶠ n in atTop, IsBoundedObservable (Z n) ∧
      DependsOn (Z n) (box (r n) : Set Site) ∧ Invariant (Z n) ∧
      (r n:ℝ) / u n * prediction (center ν (Z n)) (r n) ≤ M) :
    Tendsto (fun n => size ν (u n) (Z n)) atTop (𝓝 0) := by
  obtain ⟨ε,C,m,hε,hC,h⟩ := invariant_gain hν
  have ht := (((vanishing_ratio hu).rpow_const (Or.inr hε.le)).const_mul C).mul_const M
  rw [Real.zero_rpow hε.ne',mul_zero,zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => size_nonneg ..) ?_
  filter_upwards [hr.eventually h,hu m,hZ] with n hn hm hz
  exact (hn _ hm _ hz.1 hz.2.1 hz.2.2.1).trans
    (mul_le_mul_of_nonneg_left hz.2.2.2 (by positivity))

/-- This permits inverse-width growth in the local centered
prediction. The ray length is included in its normalization. -/
def normalized (T : Stencil) (R n : ℕ) (i : Fin 3) : Observable :=
  ((R:ℝ) / stride n) • (T.value i 1 : Observable)

theorem invariant_stencil (hν : IsFreeBoundaryState betaChi ν)
    {r R : ℕ → ℕ} {T : ℕ → Stencil} {M : ℝ}
    (hr : Tendsto r atTop atTop) (hu : Shrinks r (fun n => n+1))
    (hs : ∀ᶠ n in atTop, (T n).base ≤ r n ∧ (T n).region ⊆ box (r n))
    (hx : ∀ i, ∀ᶠ n in atTop, Invariant ((T n).value i 1) ∧
      (r n:ℝ) / depth (T n) (gap (stride n)) *
        prediction (center ν (normalized (T n) (R n) n i)) (r n) ≤ M) :
    Tendsto (Mirror.reading (mirrors T R ν)) atTop (𝓝 0) := by
  apply entry_vanishes hν
  intro i ε hε
  let Z := fun n => normalized (T n) (R n) n i
  have ht : Tendsto (fun n => size ν (depth (T n) (gap (stride n))) (Z n)) atTop (𝓝 0) := by
    refine invariant_zero (M := M) hν hr (shrinks_depth hu (hs.mono fun _ h => h.1)) ?_
    filter_upwards [hs,hx i] with n hn he
    refine ⟨(IsBoundedObservable.of_continuous ((T n).value i 1).continuous).smul _,?_,?_,he.2⟩
    · intro σ τ h
      exact congrArg (((R n:ℝ)/stride n) • ·)
        ((((T n).depends i 1).mono (Finset.coe_subset.mpr hn.2)) h)
    intro O σ τ h
    exact congrArg (((R n:ℝ)/stride n) • ·) (he.1 O σ τ h)
  refine ⟨∅,1,by simp,zero_lt_one,?_⟩
  filter_upwards [ht.eventually_le_const hε,hs,shrinks_gap hu 1] with n hn hb hg
  refine ⟨0,Fin.elim0,Fin.elim0,Fin.elim0,by simp,by simp,by simp,?_⟩
  change 1 * r n ≤ gap (stride n) at hg
  have hp : (T n).base ≤ gap (stride n) := by
    have := hb.1
    omega
  rw [show combination (m := 0) Fin.elim0 Fin.elim0 Fin.elim0 = 0 by simp [combination],
    sub_zero,weighted,Pi.smul_apply,size_smul,entry_size hν _ _ hp]
  simpa only [Z,normalized,size_smul] using hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
