module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Clip
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Layer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport.Truncate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport.Gather
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The split of a whole family of layers at levels which decrease with
the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory Reference
open Critical Stress.Fixed Meet
open Meet.Reading (Hilbert)
open Real (exp)
open Feedback
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical ENNReal

variable {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]

/-- The bounded layers. -/
def middle (p : Letters B) (e d : ℝ) (z : ∀ r, Word B r → ℝ) (r : ℕ) : Word B r → ℝ :=
  bounded p (e/2*exp (-(2*d*r))) (z r)

/-- The rest beyond the bounded layers. -/
def leftover (p : Letters B) (e d : ℝ) (R : ℕ) (z : ∀ r, Word B r → ℝ) (r : ℕ) (y : Word B r) : ℝ :=
  if r < R then z r y-middle p e d z r y else z r y

theorem layer_bound {p : Letters B} {k : ℕ} {d D : ℝ} {z : ∀ r, Word B r → ℝ} (hz : Decays p k d D z)
    (r : ℕ) : exp (d*r)*layer_size p k z r ≤ D :=
  (hz.summable.le_tsum r fun _ _ => mul_nonneg (Real.exp_pos _).le lpNorm_nonneg).trans hz.bound

theorem leftover_decays {d d₀ : ℝ} (hd : 0 < d) (hd₀ : 2*d ≤ d₀) (N : ℕ) : ∃ S > (0:ℝ),
    ∀ {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] {p : Letters B} {k R : ℕ}
      {z : ∀ r, Word B r → ℝ} {τ e : ℝ}, 0 < k → 0 ≤ τ → 0 < e → Decays p ((N+1)*k) d₀ τ z →
      (∀ r, wordMean p r (z r) = 0) →
      Decays p k d (S*(τ*(2*τ/e)^N)+exp (-(d*R))*τ) (leftover p e d R z) := by
  have hgeo : Summable fun r : ℕ => exp (-(d*r)) := by
    refine (summable_geometric_of_lt_one (Real.exp_pos (-d)).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd))).congr fun r => ?_
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  have hS₀ : 0 ≤ ∑' r : ℕ, exp (-(d*r)) := tsum_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨2*(∑' r : ℕ, exp (-(d*r)))+1,by linarith only [hS₀],?_⟩
  intro B _ _ _ p k R z τ e hk hτ he hz hmean
  let a := τ*(2*τ/e)^N
  have ha : 0 ≤ a := by positivity
  have hpoint (r : ℕ) : exp (d*(r:ℝ))*layer_size p k (leftover p e d R z) r ≤
      2*a*exp (-(d*r))+exp (-(d*R))*(exp (d₀*r)*layer_size p ((N+1)*k) z r) := by
    have hn : 0 ≤ layer_size p ((N+1)*k) z r := lpNorm_nonneg
    by_cases hr : r < R
    · have hY : 0 < e/2*exp (-(2*d*r)) := by positivity
      have h₁ : layer_size p k (leftover p e d R z) r ≤ 2*(layer_size p ((N+1)*k) z r^(N+1)/
          (e/2*exp (-(2*d*r)))^N) := by
        have h₂ : leftover p e d R z r = fun y => z r y-bounded p (e/2*exp (-(2*d*r))) (z r) y :=
          funext fun y => ite_eq_left hr
        unfold layer_size
        rw [h₂]
        exact rest_moment hY (hmean r) hk N
      have h₂ : layer_size p ((N+1)*k) z r ≤ τ*exp (-(d₀*r)) := by
        have h₃ := mul_le_mul_of_nonneg_right (layer_bound hz r) (Real.exp_pos (-(d₀*r))).le
        rwa [mul_right_comm,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at h₃
      have h₃ : layer_size p ((N+1)*k) z r^(N+1)/(e/2*exp (-(2*d*r)))^N ≤
          a*exp (-(2*d*r)) := by
        rw [div_le_iff₀ (pow_pos hY N)]
        refine (pow_le_pow_left₀ hn h₂ (N+1)).trans ?_
        have h₄ : a*exp (-(2*d*r))*(e/2*exp (-(2*d*r)))^N = τ^(N+1)*exp (-(2*d*r))^(N+1) := by
          unfold a
          rw [mul_pow,div_pow,div_pow,mul_pow]
          field_simp
          ring
        rw [h₄,mul_pow]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le
          (Real.exp_le_exp.mpr ?_) _) (pow_nonneg hτ _)
        have := mul_le_mul_of_nonneg_right hd₀ (Nat.cast_nonneg (α := ℝ) r)
        linarith only [this]
      have h₄ : 0 ≤ exp (-(d*R))*(exp (d₀*r)*layer_size p ((N+1)*k) z r) := by positivity
      calc
        _ ≤ exp (d*r)*(2*(a*exp (-(2*d*r)))) := mul_le_mul_of_nonneg_left
          (h₁.trans (mul_le_mul_of_nonneg_left h₃ zero_le_two)) (Real.exp_pos _).le
        _ = 2*a*exp (-(d*r)) := by
          rw [show -(d*(r:ℝ)) = d*r+-(2*d*r) by ring,Real.exp_add]
          ring
        _ ≤ _ := le_add_of_nonneg_right h₄
    · have h₁ : leftover p e d R z r = z r := funext fun y => ite_eq_right hr
      have h₂ : layer_size p k (leftover p e d R z) r ≤ layer_size p ((N+1)*k) z r := by
        unfold layer_size
        rw [h₁,← toReal_eLpNorm,← toReal_eLpNorm]
        exact ENNReal.toReal_mono (Transport.expand_memLp p (box r) (z r) _).ne
          (eLpNorm_le_eLpNorm_of_exponent_le (by
            exact_mod_cast Nat.le_mul_of_pos_left k (Nat.succ_pos N)))
      have h₃ : exp (d*r) ≤ exp (-(d*R))*exp (d₀*r) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h₄ : (R:ℝ) ≤ r := Nat.cast_le.mpr (not_lt.mp hr)
        have h₅ := mul_le_mul_of_nonneg_left h₄ hd.le
        have h₆ := mul_le_mul_of_nonneg_right hd₀ (Nat.cast_nonneg (α := ℝ) r)
        linarith only [h₅,h₆]
      have h₄ : 0 ≤ 2*a*exp (-(d*r)) := by positivity
      calc
        _ ≤ exp (-(d*R))*exp (d₀*r)*layer_size p ((N+1)*k) z r :=
          mul_le_mul h₃ h₂ lpNorm_nonneg (by positivity)
        _ = exp (-(d*R))*(exp (d₀*r)*layer_size p ((N+1)*k) z r) := mul_assoc _ _ _
        _ ≤ _ := le_add_of_nonneg_left h₄
  have hsum := (hgeo.mul_left (2*a)).add (hz.summable.mul_left (exp (-(d*R))))
  have hs : Summable fun r : ℕ => exp (d*(r:ℝ))*layer_size p k (leftover p e d R z) r :=
    hsum.of_nonneg_of_le (fun r => mul_nonneg (Real.exp_pos _).le lpNorm_nonneg) hpoint
  refine ⟨hs,(hs.tsum_le_tsum hpoint hsum).trans ?_⟩
  rw [(hgeo.mul_left (2*a)).tsum_add (hz.summable.mul_left _),tsum_mul_left,tsum_mul_left]
  have h₁ := mul_le_mul_of_nonneg_left hz.bound (Real.exp_pos (-(d*R))).le
  change _ ≤ (2*(∑' r : ℕ, exp (-(d*r)))+1)*a+exp (-(d*R))*τ
  linarith only [h₁,ha]

theorem split_sum {p : Letters B} {k R : ℕ} {d D D' e d' : ℝ} {z : ∀ r, Word B r → ℝ} (hd : 0 < d)
    (hk : 1 ≤ k) (hz : Decays p (2*k) d D z) (hr : Decays p (2*k) d D' (leftover p e d' R z)) :
    summed p z = ∑ r ∈ range R, (Hilbert.tests p).expand (box r) (middle p e d' z r)+
      summed p (leftover p e d' R z) := by
  let f (r : ℕ) : Hilbert p := if r < R then (Hilbert.tests p).expand (box r) (middle p e d' z r) else 0
  have h₁ : HasSum f (∑ r ∈ range R, (Hilbert.tests p).expand (box r) (middle p e d' z r)) := by
    have h₂ : HasSum f (∑ r ∈ range R, f r) := hasSum_sum_of_ne_finset_zero fun r hr =>
      ite_eq_right (mt mem_range.mpr hr)
    rwa [sum_congr rfl fun r hr => (ite_eq_left (mem_range.mp hr) : f r = _)] at h₂
  have h₂ := h₁.add (Transport.summed_hasSum hd hk hr)
  refine (Transport.summed_hasSum hd hk hz).unique (h₂.congr_fun fun r => ?_)
  by_cases h : r < R
  · have h₃ : z r = middle p e d' z r+leftover p e d' R z r := by
      funext y
      change z r y = middle p e d' z r y+leftover p e d' R z r y
      rw [show leftover p e d' R z r y = z r y-middle p e d' z r y from ite_eq_left h]
      ring
    change _ = f r+_
    rw [show f r = (Hilbert.tests p).expand (box r) (middle p e d' z r) from ite_eq_left h]
    conv_lhs => rw [h₃]
    rw [← Meet.Correction.expand_apply,map_add,Meet.Correction.expand_apply,
      Meet.Correction.expand_apply]
  · change _ = f r+_
    rw [show f r = 0 from ite_eq_right h,zero_add,
      show leftover p e d' R z r = z r from funext fun y => ite_eq_right h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
