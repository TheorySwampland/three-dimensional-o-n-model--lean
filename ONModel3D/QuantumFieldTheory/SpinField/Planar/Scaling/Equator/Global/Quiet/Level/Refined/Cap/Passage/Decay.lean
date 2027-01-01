module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Decay.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Passage.Residual

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Decay.Small
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single dyadic price controls every member of a uniformly truncated family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Passage

open Real Filter
open scoped Topology

variable {s q a C A B : ℝ} {n : ℕ}

open Set Metric
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra
open Quarter (Square Even)
open Piece (amount)
open Section (charge)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x y Ω : H} {N S T : Set ℂ} {p : ℂ} {R : ℝ}

open Refined.Decay (power tends price small bound)
variable [TopologicalSpace.SeparableSpace H] {X : ℕ → H}

theorem decay (w : Seamless M) (d : Read.Dyadic.Detects M Ω)
    (hΩ : ‖Ω‖ = 1) (v : Exterior M Ω X C B q) (h : Error M Ω X C q)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hq : 1 < q) (hq' : q ≤ 2) :
    Uniform M Ω X := by
  intro n R hR
  obtain ⟨A,hA,hg⟩ := Piece.growth w d n hR
  refine ⟨1+1024*(B+1),(q-1)/2,by positivity,half_pos (sub_pos.mpr hq),?_⟩
  have ht : Tendsto (fun s : ℝ => B*s^q + 4*s^2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,add_zero,Real.rpow_two] using
      ((power (zero_lt_one.trans hq)).const_mul B).add
        ((power (show (0:ℝ)<2 by norm_num)).const_mul 4)
  filter_upwards [self_mem_nhdsWithin,v,hg,tends.eventually (eventually_ge_atTop 62),
    tends.eventually (eventually_ge_atTop C),ht.eventually_le_const zero_lt_one,h n R hR,
    price hA hB hq hq'] with s hs hv h₁ hk hc he hd hp N S T u j
  change 0 < s at hs
  rw [← Refined.Decay.small hs] at he
  obtain ⟨p,hm,hu⟩ := Piece.containing u hs
  obtain ⟨z,y,hz,hy,hf,hl,ht',hj⟩ := hv p hm j
  have hb := (Refined.Decay.bound w hΩ hz hy hf hl hA hB hC hs hk hc he hu (h₁ _ _ _ u p hu) u).trans hp
  have ht₀ := abs_sub_le (charge M (X j) Ω N S T) (charge M z Ω N S T) 0
  rw [sub_zero,sub_zero] at ht₀
  refine ht₀.trans
    ((add_le_add (hd N S T u j z hz ht' hj) hb).trans_eq ?_)
  unfold Dyadic.cost
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Passage
