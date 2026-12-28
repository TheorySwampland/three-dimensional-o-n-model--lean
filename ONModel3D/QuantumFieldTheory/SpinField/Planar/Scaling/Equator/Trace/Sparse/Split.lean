module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Invariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Criterion

/-! # Different prediction scales for a column and its increments -/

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

variable {V : ℕ → Column} {r : ℕ → ℕ} {F : ℕ → Observable} {M : ℝ}

theorem invariant_change (hν : IsFreeBoundaryState betaChi ν)
    (hr : Tendsto r atTop atTop) (hu : Shrinks r (fun d => d))
    (hs : ∀ᶠ d in atTop, Ready (V d) ∧ divergence (V d) = F (2*d) - F d)
    (he : ∀ i, ∀ᶠ d in atTop, DependsOn (V d i) (box (r d) : Set Site) ∧
      Invariant (V d i) ∧ (r d:ℝ) / gap (2*d) * prediction (center ν (V d i)) (r d) ≤ M) :
    Stable ν F := by
  have hsmall : Shrinks r (fun d => gap (2*d)) := by
    intro m
    filter_upwards [hu m] with d hd
    exact hd.trans ((show d ≤ 2*d by omega).trans (gap_ge _))
  have ht (i) : Tendsto (fun d => size ν (gap (2*d)) (V d i)) atTop (𝓝 0) := by
    refine invariant_zero (M := M) hν hr hsmall ?_
    filter_upwards [hs,he i] with d hD h
    exact ⟨(hD.1 i).1,h⟩
  have hx : Tendsto (fun d => energy ν (2*d) (V d)) atTop (𝓝 0) := by
    simpa only [energy,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ => (ht i).pow 2)
  intro ε hε
  filter_upwards [hs,hx.eventually_le_const hε] with d hd hh
  exact ⟨V d,hd.1,hd.2,hh⟩

theorem initial_cost (hν : IsFreeBoundaryState betaChi ν)
    {U : ℕ → Column}
    (hs : ∀ᶠ d in atTop, 1 ≤ r d ∧ 9*r d ≤ gap d ∧ Ready (U d) ∧ divergence (U d) = F d)
    (he : ∀ i, ∀ᶠ d in atTop, DependsOn (U d i) (box (r d) : Set Site) ∧
      prediction (U d i) (r d) ≤ M) :
    ∃ C : ℝ, ∀ᶠ d in atTop, Lift ν d (F d) C := by
  obtain ⟨C,hC,h⟩ := decay hν
  have hf := (eventually_all_finset (Finset.univ : Finset (Fin 3))).mpr (fun i _ => he i)
  refine ⟨3*(C*M)^2,?_⟩
  filter_upwards [hs,hf] with d hd hh
  apply Adjustment.lift
  refine ⟨_,hd.2.2.1,hd.2.2.2,fun i => ?_⟩
  obtain ⟨hr,hg,hu,_⟩ := hd
  obtain ⟨hi,hp⟩ := hh i (Finset.mem_univ i)
  have ht : ((r d:ℝ)/gap d)^(1/2:ℝ) ≤ 1 := by
    apply Real.rpow_le_one (by positivity) _ (by norm_num)
    apply (div_le_one (Nat.cast_pos.mpr (by omega : 0 < gap d))).mpr
    exact_mod_cast (show r d ≤ gap d by omega)
  exact (h _ _ hr hg _ (hu i).1 hi).trans
    (mul_le_mul (mul_le_of_le_one_right hC.le ht) hp (prediction_nonneg ..) hC.le)

/-- Use a remote free wall to control the initial column. For the
difference of consecutive columns it suffices to test a wall at
its own support scale, allowing inverse-width growth. -/
theorem sparse_of_scales {e : Experiment ν} {T : ℕ → Stencil} {R : ℕ → ℕ}
    {U : ℕ → Column} {s : ℕ → ℕ} {B : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hm : e.mirror = mirrors T R ν)
    (h : Source T R F)
    (hi : ∀ᶠ d in atTop, 1 ≤ s d ∧ 9*s d ≤ gap d ∧ Ready (U d) ∧ divergence (U d) = F d)
    (hb : ∀ i, ∀ᶠ d in atTop, DependsOn (U d i) (box (s d) : Set Site) ∧
      prediction (U d i) (s d) ≤ B)
    (hr : Tendsto r atTop atTop) (hu : Shrinks r (fun d => d))
    (hs : ∀ᶠ d in atTop, Ready (V d) ∧ divergence (V d) = F (2*d) - F d)
    (he : ∀ i, ∀ᶠ d in atTop, DependsOn (V d i) (box (r d) : Set Site) ∧
      Invariant (V d i) ∧ (r d:ℝ) / gap (2*d) * prediction (center ν (V d i)) (r d) ≤ M) :
    (e.trial hν).Sparse := by
  obtain ⟨C,hC⟩ := initial_cost hν hi hb
  exact (invariant_change hν hr hu hs he).sparse hν hm h hC

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
