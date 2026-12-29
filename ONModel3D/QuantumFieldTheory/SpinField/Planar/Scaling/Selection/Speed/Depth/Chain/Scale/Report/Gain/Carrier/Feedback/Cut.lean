module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Dual.Cut
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Feedback.Holder
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.DualCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The part of a normalized test above a height costs a fixed
negative power of that height. The price is paid by a slightly
higher moment of the local energy. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback

open Finset Reference
open Meet (Pair)
open Meet.Reading (positive record)
open Meet.Taylor (table)
open Real (conjExponent)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine (clip_diff)
open Gain.Interior (pairing)

theorem remainder_moment (P : Pair) (f : P.Ω → ℝ) {T r u : ℝ} (hT : 0 < T) (hr : 0 < r)
    (hu : r ≤ u) : mixtureMoment P r (f - clip T f) ≤ T^(r-u) * mixtureMoment P u f := by
  unfold mixtureMoment
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  have hw : 0 ≤ (P.p x+P.q x)/2 :=
    div_nonneg (add_nonneg (P.left x hx) (P.right x hx)) zero_le_two
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hw
  rcases le_or_gt |f x| T with h | h
  · obtain ⟨h₁,h₂⟩ := abs_le.mp h
    rw [Pi.sub_apply,clip,min_eq_left h₂,max_eq_right h₁,sub_self,abs_zero,Real.zero_rpow hr.ne']
    positivity
  have hf := hT.trans h
  refine (Real.rpow_le_rpow (abs_nonneg _) (clip_diff (f x) T hT.le) hr.le).trans ?_
  calc
    _ = |f x|^(r-u) * |f x|^u := by rw [← Real.rpow_add hf,sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hT h.le (sub_nonpos.mpr hu)) (by positivity)

/-- The gain left by the two dual exponents. -/
noncomputable def margin (k : ℕ) : ℝ := 1/(2*(k:ℝ)-2)

theorem margin_pos {k : ℕ} (hk : 2 ≤ k) : 0 < margin k := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  exact one_div_pos.mpr (by linarith)

theorem margin_le {k : ℕ} (hk : 2 ≤ k) : margin k ≤ 1 := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  exact (div_le_one (by linarith)).mpr (by linarith)

private theorem exponents {k : ℕ} (hk : 2 ≤ k) :
    let r := conjExponent ((2*k:ℕ):ℝ)
    let u := conjExponent (k:ℝ)
    0 < r ∧ r ≤ u ∧ -margin k*r = r-u := by
  intro r u
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : 0 < (k:ℝ)-1 := by linarith
  have h₂ : 0 < 2*(k:ℝ)-1 := by linarith
  have hr : r = 2*k/(2*k-1) := by unfold r conjExponent; push_cast; rfl
  have hu : u = k/(k-1) := rfl
  rw [hr,hu]
  refine ⟨by positivity,?_,?_⟩
  · rw [div_le_div_iff₀ h₂ h₁]
    linarith
  · unfold margin
    rw [show 2*(k:ℝ)-2 = 2*(k-1) by ring]
    field_simp
    ring

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m N s t k : ℕ} {K : Channel (width m) A} {p : Letters A} {q : ℕ → Letters A} {κ : ℝ}

theorem remainder (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)
    (h : N ≤ s) (f : Word A N → ℝ) (hs : ∀ j < t, K.push (q j) = q (j+1)) (i : ℕ) (hi : i ≤ t)
    (hk : 2 ≤ k) (hf : mixtureMoment (record p (q 0) (box N)) (conjExponent (k:ℝ)) f ≤ 1)
    {T : ℝ} (hT : 0 < T) (G : Word A (Tree.combine s m) → ℝ) {E : ℝ} (hE : 0 ≤ E)
    (hG : (table (q i) (positive (hq i) hκ) (box (Tree.combine s m))).mean
      (fun x => |G x|^(2*k)) ≤ E^(2*k)) :
    |pairing hc (positive (hq i) hκ) s (Spatial.clipped hc hκ hq h (f-clip T f) i) G| ≤
      4*T^(-margin k)*E := by
  obtain ⟨hr,hu,hexp⟩ := exponents hk
  let r := conjExponent ((2*k:ℕ):ℝ)
  let u := conjExponent (k:ℝ)
  let P := record p (q 0) (box N)
  let ρ := T^(-margin k)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hT _
  let g := ρ⁻¹ • (f-clip T f)
  have hg : mixtureMoment P r g ≤ 1 := by
    have he : mixtureMoment P r g = (ρ^r)⁻¹ * mixtureMoment P r (f-clip T f) := by
      unfold mixtureMoment
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      change (P.p x+P.q x)/2*|ρ⁻¹*(f-clip T f) x|^r = _
      rw [abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _),abs_of_pos (inv_pos.mpr hρ),
        Real.inv_rpow hρ.le,mul_left_comm]
    have hpow : ρ^r = T^(r-u) := by
      rw [← Real.rpow_mul hT.le]
      exact congrArg (T^·) hexp
    rw [he,hpow,inv_mul_le_iff₀ (Real.rpow_pos_of_pos hT _),mul_one]
    exact (remainder_moment P f hT hr hu).trans
      (mul_le_of_le_one_right (Real.rpow_nonneg hT.le _) hf)
  have hs' : f-clip T f = ρ • g := by
    unfold g
    rw [smul_smul,mul_inv_cancel₀ hρ.ne',one_smul]
  rw [hs',clipped_smul,pairing_smul,abs_mul,abs_of_pos hρ]
  have hh := Gain.Interior.pairing_moment hc hκ hq h g hs i hi (k := 2*k) (by omega) hg G hE hG
  exact (mul_le_mul_of_nonneg_left hh hρ.le).trans_eq (by unfold ρ; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback
