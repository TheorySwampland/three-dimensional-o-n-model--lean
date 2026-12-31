module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Outer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Any fixed exponential cost can be absorbed by a sufficiently high spatial difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Recovery.Smooth.Exterior (information core outside)
open Meet.Restart (Tight)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {μ : FieldLaw 2} {U : Reader A} {V : Finset Site} {f : Test A}
    {C R D : ℝ} {K p : ℕ}

theorem damping (hd : Decay μ p K D) (hr : 0 < R) (hp : R < 2^p)
    (hu : Tight U) (hf : Reads V f) (a : Site) {G : ℕ → Field 2 → ℝ}
    (hg : ∀ᶠ n in atTop, Measurable[information (outside (radius n))] (G n))
    (hb : ∀ᶠ n in atTop, ∀ ω, |G n ω| ≤ C * R^n) :
    Tendsto (fun n => ((fwdDiff a)^[p] (pairing μ (value U.sensor f) (G n))) 0)
      atTop (𝓝 0) := by
  obtain ⟨r,h₁,h₂⟩ := core_value hu hf
  obtain ⟨s,hs⟩ := (StatisticalMechanics.eventually_subset_box {a}).exists
  have ha : a ∈ box s := hs (Finset.mem_singleton_self _)
  have hq := (div_lt_one (by positivity : (0:ℝ) < 2^p)).mpr hp
  have hw := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq).const_mul
    (D * (↑(r+p*s):ℝ)^p * C)
  rw [mul_zero] at hw
  have ht (ω : Field 2) : |value U.sensor f ω| ≤ 1 :=
    (abs_of_nonneg (value_unit U.sensor hf ω).1).trans_le (value_unit U.sensor hf ω).2
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hw
  filter_upwards [hg,hb,radius_limit.eventually_ge_atTop (2*(K*(r+p*s)))] with n hn hm he
  rw [Real.norm_eq_abs]
  refine (hd r s _ h₁ he a ha _ _ _ h₂ hn ht hm).trans_eq ?_
  rw [div_pow,div_pow,radius,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,← pow_mul,
    Nat.mul_comm n p]
  ring

theorem eventual_difference {F G : ℕ → Site → ℝ} (a : Site) (p : ℕ)
    (h : ∀ x, ∀ᶠ n in atTop, F n x = G n x) (x : Site) :
    ∀ᶠ n in atTop, ((fwdDiff a)^[p] (F n)) x = ((fwdDiff a)^[p] (G n)) x := by
  induction p generalizing x with
  | zero => exact h x
  | succ p ih =>
    filter_upwards [ih (x+a),ih x] with n h₁ h₂
    simp only [Function.iterate_succ_apply',fwdDiff,h₁,h₂]

theorem difference_move (F : Site → ℝ) (a z : Site) (p : ℕ) :
    ((fwdDiff a)^[p] F) z = ((fwdDiff a)^[p] (fun y => F (z+y))) 0 := by
  have he (p : ℕ) (y : Site) : ((fwdDiff a)^[p] F) (z+y) =
      ((fwdDiff a)^[p] (fun x => F (z+x))) y := by
    induction p generalizing y with
    | zero => rfl
    | succ p ih =>
      simp only [Function.iterate_succ_apply',fwdDiff,add_assoc,ih]
  simpa only [add_zero] using he p 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
