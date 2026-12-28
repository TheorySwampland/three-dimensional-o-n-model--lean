module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Hole.Concavity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Pin
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Derivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Angular profiles with nonnegative curvature

The two inequalities are stable under pointwise limits. They will be
used for soft fields and then for a pair of hard pins.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open MeasureTheory Filter NonGaussian
open scoped Topology

open Angle LayerBridge.Twist Real Set

structure Profile (F : Circle → ℝ) (K : ℝ) : Prop where
  positive : ∀ z, 0 < F z
  nonneg : 0 ≤ K
  slope : ∀ z w, XY.re w ≤ XY.re z →
    (1 + K * (XY.re z - XY.re w)) * F w ≤ F z
  pair : ∀ z, F z * F (-z) ≤ F quarter ^ 2
  parallel : F 1 ≤ exp (2 * K) * F quarter

theorem neg_re (z : Circle) : XY.re (-z) = -XY.re z := by
  simp [XY.re]

theorem quarter_re : XY.re quarter = 0 := rfl

theorem one_re : XY.re 1 = 1 := rfl

theorem re_interval (z : Circle) : -1 ≤ XY.re z ∧ XY.re z ≤ 1 :=
  abs_le.mp ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe z))

theorem exp_re (θ : ℝ) : XY.re (Circle.exp θ) = Real.cos θ := by
  rw [XY.re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

theorem exp_im (θ : ℝ) : XY.im (Circle.exp θ) = Real.sin θ := by
  rw [XY.im, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

variable {F : Circle → ℝ} {K : ℝ}

theorem profile_of_formula {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Set.univ)
    (hl : Located f) (hg : Growth f) (hk : deriv f 0 = -(K : ℂ) * f 0)
    (hp : ∀ z, 0 < F z) (hK : 0 ≤ K)
    (he : ∀ z, F z = ‖f ((1 - XY.re z : ℝ) : ℂ)‖) : Profile F K := by
  have hn (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 2) : f x ≠ 0 := by
    have hu : 1 - x ∈ Icc (-1 : ℝ) 1 := by constructor <;> linarith [hx.1, hx.2]
    obtain ⟨θ, _, hθ⟩ := Real.surjOn_cos hu
    have h := hp (Circle.exp θ)
    rw [he, exp_re, hθ, sub_sub_cancel] at h
    exact norm_pos_iff.mp h
  have hm (z : Circle) : 1 - XY.re z ∈ Icc (0 : ℝ) 2 :=
    ⟨sub_nonneg.mpr (re_interval z).2, by linarith [(re_interval z).1]⟩
  refine ⟨hp, hK, ?_, ?_, ?_⟩
  · intro z w h
    rw [he z, he w, show XY.re z - XY.re w = (1 - XY.re w) - (1 - XY.re z) by ring]
    exact defect_tilt hf hl hg hn hk (hm z) (hm w) (sub_le_sub_left h 1)
  · intro z
    rw [he z, he (-z), he quarter, quarter_re, sub_zero, Complex.ofReal_one]
    exact defect_pair hf hl hg hn (hm z) (hm (-z)) (by rw [neg_re]; ring)
  · have hn₀ : f 0 ≠ 0 := by simpa using hn 0 (by norm_num)
    have h := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp (log_quarter_le hf hl hg hk))
    rw [exp_log (norm_pos_iff.mpr hn₀), exp_add,
      exp_log (norm_pos_iff.mpr (by simpa using hl.ne (t := 1) le_rfl : f 1 ≠ 0))] at h
    rw [he 1, he quarter, one_re, quarter_re, sub_zero, sub_self,
      Complex.ofReal_zero, Complex.ofReal_one]
    exact h

theorem Profile.mono (h : Profile F K) {z w : Circle} (hz : XY.re w ≤ XY.re z) :
    F w ≤ F z :=
  (le_mul_of_one_le_left (h.positive w).le
    (le_add_of_nonneg_right (mul_nonneg h.nonneg (sub_nonneg.mpr hz)))).trans (h.slope z w hz)

theorem Profile.limit {ι : Type} {l : Filter ι} [NeBot l]
    {G : ι → Circle → ℝ} {L : ι → ℝ} (hp : ∀ z, 0 < F z)
    (h : ∀ᶠ i in l, Profile (G i) (L i))
    (hg : ∀ z, Tendsto (fun i => G i z) l (𝓝 (F z))) (hl : Tendsto L l (𝓝 K)) :
    Profile F K := by
  refine ⟨hp, ge_of_tendsto hl (h.mono fun _ hi => hi.nonneg), ?_, ?_, ?_⟩
  · exact fun z w hz => le_of_tendsto_of_tendsto
      (((hl.mul_const _).const_add 1).mul (hg w)) (hg z) (h.mono fun _ hi => hi.slope _ _ hz)
  · exact fun z => le_of_tendsto_of_tendsto ((hg z).mul (hg (-z))) ((hg quarter).pow 2)
      (h.mono fun _ hi => hi.pair z)
  · exact le_of_tendsto_of_tendsto (hg 1) (((hl.const_mul 2).rexp).mul (hg quarter))
      (h.mono fun _ hi => hi.parallel)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole
end
