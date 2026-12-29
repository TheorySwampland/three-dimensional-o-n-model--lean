module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Rough.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Derivative.Integral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A uniform second moment for a real input and its derivative
controls the second moment of the change between two nearby times.
The time of the comparison is independent of the test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Rough

open Critical NonGaussian Filter MeasureTheory
open Speed (spacing)
open Observation (generator)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}
    {d : Spacing} {x : ℝ}

variable {F G D : Ω → ℝ} {K : ℝ}

private theorem mixed (hf : Square ν F K) (hg : Square ν G K) (hd : Square ν D K) :
    |∫ σ, 2 * (F σ-G σ) * D σ ∂ν.toMeasure| ≤ 5*K := by
  have hu : Continuous fun σ => 2 * (F σ-G σ) * D σ :=
    (continuous_const.mul (hf.continuous.sub hg.continuous)).mul hd.continuous
  have hi := ((hf.integrable.add hg.integrable).const_mul 2).add hd.integrable
  refine abs_integral_le_integral_abs.trans ((integral_mono
    (hu.abs.integrable_of_hasCompactSupport (.of_compactSpace _)) hi (fun σ => ?_)).trans ?_)
  · change |2*(F σ-G σ)*D σ| ≤ 2*((F σ)^2+(G σ)^2)+(D σ)^2
    exact abs_le.mpr ⟨by nlinarith only [sq_nonneg (F σ+G σ),sq_nonneg (F σ-G σ+D σ)],
      by nlinarith only [sq_nonneg (F σ+G σ),sq_nonneg (F σ-G σ-D σ)]⟩
  rw [integral_add' ((hf.integrable.add hg.integrable).const_mul _) hd.integrable,
    integral_const_mul,integral_add' hf.integrable hg.integrable]
  linarith only [hf.bound,hg.bound,hd.bound]

theorem squared_difference {T y : ℝ} {F D : ℝ → Ω → ℝ}
    (h : ∀ r > T, Square ν (F r) K ∧ Square ν (D r) K ∧ ∀ σ,
      ContinuousAt (Function.uncurry F) (r,σ) ∧
      ContinuousAt (Function.uncurry D) (r,σ) ∧
      HasDerivAt (fun s => F s σ) (D r σ) r)
    (hx : T < x) (hy : T < y) :
    Square ν (fun σ => F x σ - F y σ) (5*K*|x-y|) := by
  let A (s : ℝ) := ∫ σ, (F s σ - F y σ)^2 ∂ν.toMeasure
  let B (s : ℝ) := ∫ σ, 2 * (F s σ - F y σ) * D s σ ∂ν.toMeasure
  have hY := (h y hy).1
  have hd (r : ℝ) (hr : T < r) : HasDerivAt A (B r) r := by
    refine Seed.local_derivative (μ := ν.toMeasure) (A := fun t σ => (F t σ-F y σ)^2)
      (B := fun t σ => 2 * (F t σ-F y σ) * D t σ) ?_
    filter_upwards [lt_mem_nhds hr] with s hs
    obtain ⟨hu,_,hh⟩ := h s hs
    refine ⟨(hu.continuous.sub hY.continuous).pow 2,fun σ => ?_⟩
    obtain ⟨h₁,h₂,h₃⟩ := hh σ
    have hc : ContinuousAt (fun z : ℝ × Ω => F y z.2) (s,σ) :=
      (hY.continuous.comp continuous_snd).continuousAt
    have hz := (continuousAt_const (y := (2:ℝ))).mul (h₁.sub hc)
    refine ⟨hz.mul h₂,?_⟩
    simpa only [Nat.cast_ofNat, Nat.reduceSub,pow_one] using
      (h₃.sub_const (F y σ)).fun_pow 2
  have hb (r : ℝ) (hr : r ∈ Set.Ioi T) : ‖B r‖ ≤ 5*K :=
    (Real.norm_eq_abs _).trans_le (mixed (h r hr).1 hY (h r hr).2.1)
  have he := (convex_Ioi T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => (hd r hr).hasDerivWithinAt) hb hy hx
  rw [show A y = 0 by simp [A],sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at he
  exact ⟨(h x hx).1.continuous.sub hY.continuous,(le_abs_self (A x)).trans he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Rough
