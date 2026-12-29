module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Bound.Disk
import UniqueCFT.Entropy.Strip.Width
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform motion of the strip gap in physical units. A bound at
every logarithmic time controls the full interval of rescaled widths
around two. No asymptotic condition on the mesh sequence is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

open MeasureTheory Filter Set

open scoped Topology
open UniqueCFT.Entropy
open NonGaussian (betaChi)
open Real Metric UniqueCFT.Entropy.Sweep
open Plane (entropy)

variable {S : Finset Sweep.Site → ℝ} {M C : ℝ}

private theorem width {N : ℝ} (hs : StripEntropy S M) (hN : 0 < N)
    (hk : ∀ t, pairLog S t ∈ Icc 0 C) :
    LipschitzOnWith (2*(2*C)/(1/2)).toNNReal (fun w => N * stripGap S (N*w))
      (ball (2:ℝ) (1-1/2)) := by
  have h₁ {a : ℝ} (ha : dist a 2 < 1) : 1 < a := by
    rw [Real.dist_eq] at ha
    linarith only [(abs_lt.mp ha).1]
  have hv : ConvexOn ℝ (ball (2:ℝ) 1) (fun w => N * stripGap S (N*w)) := by
    refine ⟨convex_ball ..,fun x hx y hy u v hu hv he => ?_⟩
    have hx' := zero_lt_one.trans (h₁ (mem_ball.mp hx))
    have hy' := zero_lt_one.trans (h₁ (mem_ball.mp hy))
    have hc := (stripRate_concave hs.submod hs.translate hs.nonneg hs.site).2
      (mul_pos hN hx') (mul_pos hN hy') hu hv he
    simp only [smul_eq_mul] at hc ⊢
    rw [show u*(N*x)+v*(N*y) = N*(u*x+v*y) by ring] at hc
    unfold stripGap
    linarith only [mul_le_mul_of_nonneg_left hc hN.le,
      congrArg (· * (N * stripCeiling S)) he]
  refine hv.lipschitzOnWith_of_abs_le (half_pos zero_lt_one) (fun a ha => ?_)
  have ha' := h₁ ha
  have hp := mul_pos hN (zero_lt_one.trans ha')
  have hh := hk (log (N*a/2))
  rw [pairLog,exp_log (half_pos hp),show 2*(N*a/2) = N*a by ring] at hh
  have hx := mul_nonneg hN.le ((mul_nonneg_iff_of_pos_left (half_pos hp)).mp hh.1)
  rw [abs_of_nonneg hx]
  have hm := le_mul_of_one_le_right hx ha'.le
  exact hm.trans (by linarith only [hh.2])

theorem strip_limit {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (t : ℕ → ℝ) (U : Ultrafilter ℕ) (s : ℝ) :
    ∃ z : ℝ, ∀ x : ℕ → ℝ, Tendsto x U (𝓝 s) →
      Tendsto (fun i => pairLog (entropy ν) (t i + x i)) U (𝓝 z) := by
  obtain ⟨C,_,hc⟩ := Bound.pair hν
  have fixed : ∀ᶠ i in U, pairLog (entropy ν) (t i+s) ∈ Icc 0 C :=
    Eventually.of_forall fun i => hc (t i+s)
  obtain ⟨z,_,hz⟩ := isCompact_Icc.ultrafilter_le_nhds'
    (U.map (fun i => pairLog (entropy ν) (t i+s))) fixed
  have hf : Tendsto (fun i => pairLog (entropy ν) (t i+s)) U (𝓝 z) := hz
  refine ⟨z,fun x hx => ?_⟩
  let u (i : ℕ) := exp (x i-s)
  have hu : Tendsto u U (𝓝 1) := by
    simpa only [sub_self,exp_zero] using (hx.sub_const s).rexp
  have hw : Tendsto (fun i => 2*u i) U (𝓝 2) := by simpa using hu.const_mul 2
  let N (i : ℕ) := exp (t i+s)
  let F (i : ℕ) (w : ℝ) := N i * stripGap (entropy ν) (N i*w)
  have he (i) : F i 2 = pairLog (entropy ν) (t i+s) := by
    simp only [F,N,pairLog,mul_comm (exp (t i+s)) 2]
  let K := (2*(2*C)/(1/2)).toNNReal
  have hl : Tendsto (fun i => F i (2*u i)) U (𝓝 z) := by
    have hd := ((tendsto_iff_dist_tendsto_zero.mp hw).const_mul (K:ℝ)).add
      (tendsto_iff_dist_tendsto_zero.mp hf)
    rw [mul_zero,zero_add] at hd
    refine tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hd)
    have h₂ : (2:ℝ) ∈ ball (2:ℝ) (1-1/2) := mem_ball_self (by norm_num)
    filter_upwards [hw.eventually (ball_mem_nhds _ (by norm_num : (0:ℝ) < 1-1/2))] with i hi
    refine (dist_triangle _ (F i 2) _).trans (add_le_add ?_ (by rw [he]))
    exact (width (Plane.strip hν) (exp_pos _) hc).dist_le_mul _ hi _ h₂
  have hv := hu.mul hl
  rw [one_mul] at hv
  refine hv.congr' (.of_forall fun i => ?_)
  have hi : u i * N i = exp (t i+x i) := by
    rw [show u i = exp (x i-s) from rfl,show N i = exp (t i+s) from rfl,
      ← exp_add,show x i-s + (t i+s) = t i+x i by ring]
  change u i * F i (2*u i) = pairLog (entropy ν) (t i + x i)
  dsimp only [F]
  rw [pairLog,← hi,← mul_assoc,show N i*(2*u i) = 2*(u i*N i) by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
