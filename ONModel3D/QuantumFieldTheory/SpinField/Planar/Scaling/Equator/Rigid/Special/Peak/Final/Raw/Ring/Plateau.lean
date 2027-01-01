module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Tail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A fixed finite collection of angular annuli is eventually
unchanged by the window parameter, uniformly on bounded profile
lengths and independently of the auxiliary chord gate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Source.Gate (width width_pos)
open scoped Topology

variable {t s u h R q a b r L : ℝ} {x : Point 2}

open Critical NonGaussian Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_one cut_zero cut_smooth)
open Source.Lattice (Window probe active_gap)

namespace Data

variable {d : Data} {C K ε D : ℝ} {m : ℕ}

def truncate (d : Data) (n : ℝ) := {d with n := n}

theorem gate_above {c y n : ℝ} (hc : 0 < c) (hy : c ≤ y) (hn : 1-log c ≤ n) :
    Source.Cap.gate n y = 1 := by
  rw [Source.Cap.gate,ite_eq_left (hc.trans_le hy)]
  exact smoothTransition.one_of_one_le (by linarith only [log_le_log hc hy,hn])

theorem stable_window {H z : ℝ} (hH : 1 ≤ H) (hz : 0 < z) :
    ∀ᶠ n in atTop, ∀ s, 0 < s → Profile.span s ≤ H →
      ∀ x, Angular.shell (Source.Gate.width s*z) x ≠ 0 → Angular.window s n x = 1 := by
  have hp := zero_lt_one.trans_le hH
  let lo := (z/10)^2/(4*H^2)
  let hi := 1+(10*z)^2
  have hl : 0 < lo := by unfold lo; positivity
  have hh : 0 < hi := by unfold hi; positivity
  filter_upwards [eventually_ge_atTop (1-log (lo/hi)),eventually_ge_atTop (1-log hi⁻¹)]
    with n hn hn'
  intro s hs hspan x hx
  have hw := width_pos hs
  have hr := mul_pos hw hz
  have hg := Angular.shell_location hr hx
  have he : Region s 0 (Source.Gate.width s*z) x := ⟨hs,⟨le_rfl,zero_le_one⟩,hr,by
    constructor <;> linarith only [hg.1,hg.2,hr]⟩
  have hq := he.variables
  have h₁ : z/10 ≤ length s ‖x‖ := by
    rw [length,le_div_iff₀ hw]
    linarith only [hg.1]
  have h₂ : length s ‖x‖ ≤ 10*z := by
    rw [length,div_le_iff₀ hw]
    linarith only [hg.2]
  have h₃ : lo ≤ Q s x := by
    unfold lo
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by positivity) h₁ 2,hq.lower,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq.unit.le hspan 2) hq.nonneg]
  have h₄ : D s x ≤ hi := add_le_add_right (hq.square.trans
    (pow_le_pow_left₀ hq.positive.le h₂ 2)) _
  have hd := D_pos hs.le x
  rw [Angular.window,Angular.window_eq hs,
    gate_above (div_pos hl hh) (div_le_div₀ hq.nonneg h₃ hd h₄) hn,
    gate_above (inv_pos.mpr hh) ((inv_le_inv₀ hh hd).mpr h₄) hn',one_mul]

theorem stable_band {H z : ℝ} (hH : 1 ≤ H) (hz : 0 < z) :
    ∀ᶠ n in atTop, ∀ m ≥ n, ∀ d : Data, 0 < d.s → Profile.span d.s ≤ H →
      (d.truncate m).band (Source.Gate.width d.s*z) = (d.truncate n).band (Source.Gate.width d.s*z) := by
  filter_upwards [eventually_forall_ge_atTop.mpr (stable_window hH hz)] with n hn
  intro m hm d hs hl
  suffices he : (d.truncate m).slice (Source.Gate.width d.s*z) = (d.truncate n).slice (Source.Gate.width d.s*z) by
    rw [band,band,he]
  funext u x
  by_cases hx : Angular.shell (Source.Gate.width d.s*z) x = 0
  · simp only [slice,hx,zero_mul]
  simp only [slice,read,reading,truncate,hn m hm _ hs hl x hx,hn n le_rfl _ hs hl x hx]

theorem stable_shell {H : ℝ} (hH : 1 ≤ H) (j : ℕ) :
    ∀ᶠ n in atTop, ∀ m ≥ n, ∀ d : Data, 0 < d.s → Profile.span d.s ≤ H →
      (d.truncate m).shell j = (d.truncate n).shell j := by
  filter_upwards [stable_band hH (by positivity : 0 < (2:ℝ)^(j+1)),
    stable_band hH (by positivity : 0 < ((2:ℝ)^j)⁻¹)] with n hn hm
  intro m h d hs hl
  unfold shell large small
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact congrArg₂ (· + ·) (hn m h d hs hl) (hm m h d hs hl)

end Data
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial
end
