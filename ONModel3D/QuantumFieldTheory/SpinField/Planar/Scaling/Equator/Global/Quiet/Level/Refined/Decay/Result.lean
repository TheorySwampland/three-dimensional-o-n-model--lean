module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Decay.Small
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Superlinear summable prices on all small windows from a
uniform even comparison and square moment control. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Decay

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

/-- An exterior surrogate is chosen at each location. The
difference of charges is paid for by preparing their normalized
difference on a fixed larger disk. -/
def Exterior (M : Set ℂ → VonNeumannAlgebra H) (Ω x : H) (C B q : ℝ) : Prop :=
  ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ p ∈ ball (0:ℂ) 6, ∃ v u, ‖v‖ = 1 ∧ ‖u‖ = 1 ∧
    Flip M Ω v u ∧ Local M Ω v u p C B q s ∧
    ‖x-v‖ ≤ s^q ∧ Prepares (M (ball 0 10)) Ω ((((s^q)⁻¹:ℝ):ℂ) • (x-v)) C

def Residual (M : Set ℂ → VonNeumannAlgebra H) (Ω x : H) (C q : ℝ) : Prop :=
  ∀ n : ℕ, ∀ R : ℝ, 12 ≤ R → ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ N S T, Dyadic.Small n s R N S T →
    ∀ v, ‖v‖ = 1 → ‖x-v‖ ≤ s^q → Prepares (M (ball 0 10)) Ω ((((s^q)⁻¹:ℝ):ℂ) • (x-v)) C →
      |charge M x Ω N S T - charge M v Ω N S T| ≤ Dyadic.cost 1 ((q-1)/2) s

variable [TopologicalSpace.SeparableSpace H]

theorem decay (w : Seamless M) (d : Read.Dyadic.Detects M Ω)
    (hΩ : ‖Ω‖ = 1) (v : Exterior M Ω x C B q) (h : Residual M Ω x C q)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hq : 1 < q) (hq' : q ≤ 2) :
    Dyadic.Decay M x Ω := by
  intro n R hR
  obtain ⟨A,hA,hg⟩ := Piece.growth w d n hR
  refine ⟨1+1024*(B+1),(q-1)/2,by positivity,half_pos (sub_pos.mpr hq),?_⟩
  have ht : Tendsto (fun s : ℝ => B*s^q + 4*s^2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,add_zero,Real.rpow_two] using
      ((power (zero_lt_one.trans hq)).const_mul B).add
        ((power (show (0:ℝ)<2 by norm_num)).const_mul 4)
  filter_upwards [self_mem_nhdsWithin,v,hg,tends.eventually (eventually_ge_atTop 62),
    tends.eventually (eventually_ge_atTop C),ht.eventually_le_const zero_lt_one,h n R hR,
    price hA hB hq hq'] with s hs hv h₁ hk hc he hd hp N S T u
  change 0 < s at hs
  rw [← small hs] at he
  obtain ⟨p,hm,hu⟩ := Piece.containing u hs
  obtain ⟨z,y,hz,hy,hf,hl,ht',hj⟩ := hv p hm
  have hb := (bound w hΩ hz hy hf hl hA hB hC hs hk hc he hu (h₁ _ _ _ u p hu) u).trans hp
  have ht₀ := abs_sub_le (charge M x Ω N S T) (charge M z Ω N S T) 0
  rw [sub_zero,sub_zero] at ht₀
  refine ht₀.trans
    ((add_le_add (hd N S T u z hz ht' hj) hb).trans_eq ?_)
  unfold Dyadic.cost
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Decay
