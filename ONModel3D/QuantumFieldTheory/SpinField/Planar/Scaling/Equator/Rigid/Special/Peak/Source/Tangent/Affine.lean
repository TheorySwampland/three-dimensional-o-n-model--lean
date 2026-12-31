module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Passage
public import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Remove the auxiliary rescaling used to place signed affine
directions inside the positive cone. No differentiability of a
response is required for the change-of-parameter identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tangent

open Filter MeasureTheory Real Set Stress.Fixed Cloud
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Expansion (affine Sites Along response curve)
open Critical
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B C κ : ℝ}
    {u : Ultrafilter ℕ} {F : ℕ → Frame}
    {a r x l v w : ℕ → ℝ} {φ : ℝ → ℝ} {z : ℕ → Site}
    {f g ω : ℕ → Point 2 → ℝ} {y : Point 2} {p q L : Point 2 → ℝ}

def change {t : ℕ → ℝ} {X : ℕ → Observable} (A : Mixed.Table u ν t X) (φ : ℝ → ℝ)
    (p q L : Point 2 → ℝ) (y : Point 2) :=
  deriv (fun s => compactPair A φ (affine p q s) L 0 y) 0

def effect (G : Frame) (a v w : ℝ) (z : Site) (f g ω : Point 2 → ℝ) :=
  deriv (fun s => G.pair v w z (affine f g s) ω/a^2) 0

theorem scale (p q : Point 2 → ℝ) (κ t : ℝ) :
    affine p ((2*κ) • q) (t/2) = affine p q (κ*t) := by
  rw [affine,affine,smul_smul,show t/2 * (2*κ) = κ*t by ring]

theorem effect_eq (G : Frame) (a v w : ℝ) (z : Site) (f g ω : Point 2 → ℝ) (κ : ℝ) :
    deriv (response G a v w z f ((2*κ) • g) ω) 0 = κ*effect G a v w z f g ω := by
  let R := fun t => G.pair v w z (affine f g t) ω/a^2
  rw [show response G a v w z f ((2*κ) • g) ω = fun s => R (κ*s) by
    funext t; rw [response,scale],deriv_comp_mul_left,mul_zero]
  rfl

variable (h : Route u F ν a r x l C φ) (A : Mixed.Table u ν (time F) (Reference.reading F a))

theorem change_eq (κ : ℝ) :
    deriv (curve A φ p ((2*κ) • q) L y) 0 = κ*change A φ p q L y := by
  let R := fun t => compactPair A φ (affine p q t) L 0 y
  rw [show curve A φ p ((2*κ) • q) L y = fun s => R (κ*s) by
    funext t; rw [curve,scale],deriv_comp_mul_left,mul_zero]
  rfl

include h

theorem effect_limit (hs : Sites u F l v w z ω y L) (hk : 0 < κ)
    (hf : Along u F z B f ((2*κ) • g) p ((2*κ) • q)) :
    Tendsto (fun i => effect (F i) (a i) (v i) (w i) (z i) (f i) (g i) (ω i))
      u (𝓝 (change A φ p q L y)) := by
  have ht := (Expansion.passage h A hs hf).2
  rw [change_eq] at ht
  have he := ht.div_const κ
  rw [mul_div_cancel_left₀ _ hk.ne'] at he
  refine he.congr fun i => ?_
  simp only [Pi.smul_apply,effect_eq,mul_div_cancel_left₀ _ hk.ne']

theorem curve_limit (hs : Sites u F l v w z ω y L) (hk : 0 < κ)
    (hf : Along u F z B f ((2*κ) • g) p ((2*κ) • q)) {δ : ℕ → ℝ}
    (hd : Tendsto δ u (𝓝 0)) (hn : ∀ᶠ i in u, δ i ≠ 0) :
    Tendsto (fun i => ((F i).pair (v i) (w i) (z i) (affine (f i) (g i) (δ i)) (ω i)/a i^2 -
      (F i).pair (v i) (w i) (z i) (f i) (ω i)/a i^2)/δ i)
      u (𝓝 (change A φ p q L y)) := by
  obtain ⟨K,hK,_⟩ := (Expansion.passage h A hs hf).1
  let Y := fun i => response (F i) (a i) (v i) (w i) (z i) (f i) (((2*κ) • g) i) (ω i)
  let E i := (Y i (δ i/κ) - Y i 0 - deriv (Y i) 0 * (δ i/κ))/δ i
  have ht : Tendsto E u (𝓝 0) := by
    have hm := hd.abs.const_mul (K/κ^2)
    rw [abs_zero,mul_zero] at hm
    have ha := (hd.div_const κ).abs
    rw [zero_div,abs_zero] at ha
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hm
    filter_upwards [hK,hn,ha.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with i hi hj hl
    unfold E
    rw [Function.comp_apply,abs_div,div_le_iff₀ (abs_pos.mpr hj)]
    refine (hi.2.2 _ hl).trans_eq ?_
    rw [mul_assoc,← sq,sq_abs]
    ring
  have he := (effect_limit h A hs hk hf).add ht
  rw [add_zero] at he
  refine he.congr' ?_
  filter_upwards [hn] with i hi
  have hy := effect_eq (F i) (a i) (v i) (w i) (z i) (f i) (g i) (ω i) κ
  change deriv (Y i) 0 = _ at hy
  have hv (t : ℝ) : Y i t =
      (F i).pair (v i) (w i) (z i) (affine (f i) (g i) (κ*t)) (ω i)/a i^2 := by
    unfold Y
    rw [response,Pi.smul_apply,scale]
  have hz : affine (f i) (g i) 0 = f i := by simp [affine]
  unfold E
  rw [hy,hv,hv,mul_div_cancel₀ _ hk.ne',mul_zero,hz]
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tangent
end
