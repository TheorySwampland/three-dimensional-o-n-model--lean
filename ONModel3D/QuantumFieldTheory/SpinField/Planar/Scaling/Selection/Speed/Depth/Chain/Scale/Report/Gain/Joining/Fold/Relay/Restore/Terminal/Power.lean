module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A local radius larger than the square root of the template scale, in sensor units, yields simultaneous power gains for displacement and for magnetic remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal

set_option maxHeartbeats 1400000

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos center)
open Reference Recovery.Letter
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Selection.Observation.Estimate
open Real Filter Finset
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : State} {hν : IsFreeBoundaryState betaChi ν}
    {m N j d k n L l u D : ℕ} {p x y : Site}
    {a : Signal.Mark} {ρ q r τ R : Spacing}
    {B C M α β δ η K : ℝ}

theorem decay (hr : 1 ≤ r.val) (hn : 1 ≤ n)
    (h : Real.sqrt r.val * (10*width l) ≤ n)
    (hβ : 0 < β) (ha : 2*β ≤ α) (hb : 4*β ≤ 1) :
    Single.gain α l n ≤ r.val^(-β) ∧
    Real.sqrt (((10*width l:ℕ):ℝ)/n) ≤ r.val^(-β) := by
  have hs : ((10*width l:ℕ):ℝ)/n ≤ r.val^(-(1/2:ℝ)) := by
    rw [Real.rpow_neg r.property.le,← Real.sqrt_eq_rpow,div_le_iff₀ (Nat.cast_pos.mpr hn),
      le_inv_mul_iff₀ (Real.sqrt_pos.mpr r.property)]
    push_cast
    exact h
  have hv : (l:ℝ)/n ≤ r.val^(-(1/2:ℝ)) :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by unfold width; omega : l ≤ 10*width l))
      (Nat.cast_nonneg _)).trans hs
  constructor
  · refine (Real.rpow_le_rpow (by positivity) hv (by linarith only [ha,hβ] : 0 ≤ α)).trans ?_
    rw [← Real.rpow_mul r.property.le]
    exact Real.rpow_le_rpow_of_exponent_le hr (by linarith only [ha])
  refine (Real.sqrt_le_sqrt hs).trans ?_
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul r.property.le]
  exact Real.rpow_le_rpow_of_exponent_le hr (by linarith only [hb])

theorem smaller (hr : 2 ≤ Real.sqrt r.val) (hd : (d:ℝ) ≤ Real.sqrt r.val)
    (h : Real.sqrt r.val * (10*width l) ≤ n) :
    d*l ≤ n ∧ 2*(10*width l) ≤ n := by
  constructor
  · have hl : (l:ℝ) ≤ 10*(width l:ℝ) := by exact_mod_cast (by unfold width; omega : l ≤ 10*width l)
    exact_mod_cast (mul_le_mul hd hl (Nat.cast_nonneg _) (Real.sqrt_nonneg _)).trans h
  exact_mod_cast (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ 10*(width l:ℝ))).trans h

theorem later (hβ : 0 < β) (d : ℕ) (C M : ℝ) :
    ∀ᶠ u : ℝ in atTop, 1 ≤ u ∧ (d:ℝ) ≤ Real.sqrt u ∧ M ≤ Real.sqrt u ∧
      C * u^(-β) ≤ 1/2 := by
  have he := (tendsto_rpow_neg_atTop hβ).const_mul C
  rw [mul_zero] at he
  filter_upwards [eventually_ge_atTop 1,Real.tendsto_sqrt_atTop.eventually_ge_atTop d,
    Real.tendsto_sqrt_atTop.eventually_ge_atTop M,
    he.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with u hu hd hm hh
  exact ⟨hu,hd,hm,hh⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal
end
