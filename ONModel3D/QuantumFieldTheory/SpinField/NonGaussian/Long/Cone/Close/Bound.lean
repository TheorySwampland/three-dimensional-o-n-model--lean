module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close.Transfer

/-! The potential theoretic input of the state reduction. The law of the clock is identified by its moments with the first mark of the killed walk, whose reading is controlled by the walk estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close

open MeasureTheory Set Metric
open Kernel (Space Green Test)
open State (Window PotentialBound rate shape potential ball)
open scoped ENNReal NNReal RealInnerProductSpace BoundedContinuousFunction

variable {U : Space → ℝ} {K : Space → ℝ≥0∞} {r B : ℝ} {e : Space}

theorem kernel_dress (h : State.Kernel U) : ∃ K, Dress U K := by
  obtain ⟨g,μ,α,A,γ,hα,hγ,hg,hA,h₁,rfl,-⟩ := h
  have hn (t : ℝ) (ht : 0 < t) : ‖Harmonic.Pair.axisPoint t‖ = t := by
    rw [Harmonic.Pair.axisPoint,Pi.norm_single,Real.norm_of_nonneg ht.le]
  have hμ : μ ≠ 0 := by
    rintro rfl
    rw [hg.axis 1 one_pos,integral_zero_measure,zero_div] at h₁
    exact zero_ne_one h₁
  refine ⟨Kernel.lift α g,Kernel.Yukawa.green hg hμ hα (hγ.trans (by norm_num)) (C := A)
    fun t ht ht' => ?_,fun x hx => (ite_eq_right hx).symm⟩
  have hk := hA (Harmonic.Pair.axisPoint t) (norm_pos_iff.mp (by rwa [hn t ht])) (by rwa [hn t ht])
  rwa [hn t ht] at hk

/-- The explicit cone rate is a window. -/
theorem Dress.rate (h : Dress U K) (hr : 0 < r) (B : ℝ) (e : Space) :
    Window (State.rate U r B e) 2 := by
  have hs : Cone.Scale (Walk.size K) := h.green.decreasing.scale
  have hb (t : ℝ) : 0 ≤ State.ball U t := by rw [h.ball]; exact ENNReal.toReal_nonneg
  refine ⟨?_,fun z => mul_nonneg (div_nonneg (by positivity) (hb _)) (State.shape_mem ..).1,
    fun z hz => by rw [State.rate,State.shape_outer hz.le,mul_zero]⟩
  have he : State.rate U r B e = fun z => B^4/Walk.size K (max r ‖z‖) * shape r B e z := by
    funext z
    rw [State.rate,h.ball]
    rcases le_total ‖z‖ r with hz|hz
    · rw [State.shape_inner hr hz,mul_zero,mul_zero]
    rw [max_eq_right hz]
  have hm (z : Space) : 0 < max r ‖z‖ := hr.trans_le (le_max_left ..)
  have hc : Continuous fun z : Space => Walk.size K (max r ‖z‖) :=
    hs.continuousOn.comp_continuous (by fun_prop) hm
  rw [he]
  exact (continuous_const.div hc fun z => (hs.pos (hm z)).ne').mul (State.continuous_shape hr B e)

/-- Survival of the continuous cone potential. -/
theorem potential_bound : PotentialBound := by
  intro ξ hξ
  obtain ⟨B,C,hB,hC,ht⟩ := Walk.Field.test hξ
  refine ⟨B,C,hB,hC,fun U hU r hr hr' e he H hL hH ρ hρ h₀ hm => ?_⟩
  obtain ⟨K,hd⟩ := kernel_dress hU
  have hb : State.Bridged U := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hb⟩ := hU
    exact hb
  have hB' : 0 < B := (by norm_num : (0:ℝ) < 8).trans_le hB
  have hP := hd.bridged hb
  have hv := Window.test (hd.rate hr B e)
  let F : Space →ᵇ ℝ := .ofNormedAddCommGroup H hL.continuous 1 hH
  have hw : Kernel.weight (State.rate U r B e) = Walk.cutoffRate K B (shape r B e) := by
    funext z
    rw [Kernel.weight,State.rate,hd.ball,Walk.cutoffRate]
  have hs : Walk.Shell K B r e (Kernel.weight (State.rate U r B e)) := by
    rw [hw]
    exact Walk.shell_of_cutoff hd.green.decreasing hB' hr he (State.continuous_shape hr B e).measurable
      (fun z => (State.shape_mem ..).1) (fun z => (State.shape_mem ..).2)
      (fun z hz => State.shape_inner hr hz) fun z h₁ h₂ h₃ => State.shape_one hr hB' h₁ h₂ h₃
  have hl := Kernel.laplace hd.green hP hv F 0 (ρ := ρ) (moments_of hρ h₀ fun j => by
    have hj := hm j
    rwa [State.chain,hd.steps_eq] at hj)
  rw [hl,hd.ball,hd.ball,← one_mul (_ * _ * _)]
  refine (le_abs_self _).trans (ht (Kernel.field hd.green hP) hr (by linarith) hs zero_le_one
    hL.continuous.measurable hH fun y => ?_)
  have := hL.dist_le_mul y 0
  rwa [Real.dist_eq,dist_zero_right,NNReal.coe_one] at this

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close
end
