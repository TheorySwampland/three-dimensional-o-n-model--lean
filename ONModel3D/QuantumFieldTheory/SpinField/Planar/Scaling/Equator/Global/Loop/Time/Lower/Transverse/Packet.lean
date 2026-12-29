module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Transverse.Velocity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Time averages lie in the generator domain and detect every nonconstant orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Transverse

open Set Filter Complex
open UniqueCFT.Geometry.Wedge (Flow Motion)
open UniqueCFT.Diamond.Domain
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {V : Flow (Motion H)} {D : TubeAxis H}
    (ha : ∀ (t : ℝ) (x : H), D.act t x = V t x)
    {x y : H}

open MeasureTheory intervalIntegral

def packet (V : Flow (Motion H)) (x : H) (s : ℝ) : H :=
  ∫ t in (0:ℝ)..s, V t x

variable [CompleteSpace H]
include ha

theorem packet_velocity (x : H) (s : ℝ) : Velocity V (packet V x s) (V s x - x) := by
  let g : ℝ → H := fun t => V t x
  let p (s : ℝ) := ∫ t in (0:ℝ)..s, g t
  have hc : Continuous g := real_cont ha x
  have hd (u : ℝ) : HasDerivAt p (g u) u :=
    integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hs : HasDerivAt (fun t => p (t+s)) (g s) 0 := by
    have he := (hd (0+s)).scomp 0 ((hasDerivAt_id' (0:ℝ)).add_const s)
    simpa only [Function.comp_def,zero_add,one_smul] using he
  have hv : (fun t => V t (packet V x s)) = (fun t => p (t+s) - p t) := by
    funext t
    change (V t).toLinearIsometry (∫ u in (0:ℝ)..s, g u) = _
    rw [← LinearIsometry.intervalIntegral_comp_comm]
    have he (u : ℝ) : (V t).toLinearIsometry (g u) = g (t+u) := by
      rw [show g (t+u) = V (t+u) x from rfl,V.add]
      rfl
    simp_rw [he]
    rw [integral_comp_add_left,add_zero,← integral_interval_sub_left
      (hc.intervalIntegrable 0 (t+s)) (hc.intervalIntegrable 0 t)]
  unfold Velocity
  rw [hv]
  have h₀ : g 0 = x := by unfold g; rw [V.zero]; rfl
  simpa only [h₀] using hs.fun_sub (hd 0)

theorem fixed (he : ∀ ε > (0:ℝ), ∃ u v : H, Velocity V u v ∧ ‖u-x‖ ≤ ε ∧
    (inner ℂ u v).im ≤ ε) (s : ℝ) : V s x = x := by
  let y := V s x - x
  have hu := annihilate ha (packet_velocity ha (I • y) (-s)) he
  rw [map_smul,← smul_sub,inner_smul_right,I_mul_im] at hu
  have h₀ : inner ℂ x (V (-s) y) = inner ℂ (V s x) y := by
    have he : V s (V (-s) y) = y := by
      change (V s * V (-s)) y = y
      rw [← V.add,add_neg_cancel,V.zero]
      rfl
    rw [← (V s).inner_map_map x,he]
  rw [inner_sub_right,h₀,← inner_sub_left] at hu
  have hm : ‖y‖ ^ 2 = 0 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact hu
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hm))

end Transverse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
