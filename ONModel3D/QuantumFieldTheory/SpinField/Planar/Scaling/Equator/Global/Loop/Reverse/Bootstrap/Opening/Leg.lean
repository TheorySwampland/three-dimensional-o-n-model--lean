module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Bootstrap.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The square-root step comparison on the two tangential legs. Each
frame has relative height 1024 times the local opening, down to the
first unresolved panel, where the actual area pays the terminal term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Arm Arm.Slot Arm.Buffer Arm.Slot.Step Arm.Opening

variable {S : Finset Sweep.Site → ℝ} {r l s C d b : ℝ} {A B Z : Set ℂ}

def Narrow (S : Finset Sweep.Site → ℝ) (C d L : ℝ) : Prop :=
  ∀ F : Frame, Jump.Test F → d ≤ F.R → F.R ≤ L → F.e/F.R ≤ 1/15000 →
    F.reading S ≤ C * √(F.e/F.R)

theorem short_root (hs : 0 < s) (hu : s ≤ 1/16000000) : s ≤ √s := by
  have h₀ := sq_sqrt hs.le
  have h₁ : √s ≤ 1 := sqrt_le_iff.mpr ⟨zero_le_one,by linarith only [hu]⟩
  exact h₀.symm.le.trans (by rw [sq]; exact mul_le_of_le_one_left (sqrt_nonneg _) h₁)

open Leg Jump

theorem leg_price (j : Side) (hr : 0 < r) (hs : 0 < s) (hu : s ≤ 1/16000000)
    (hc : 0 < C) (hd : 0 < d) (h : Narrow S C d (r/2))
    (hm : StripEntropy S b) (he : ExteriorMonotone S)
    (hz : Sweep.Window Z) (ha : Sweep.Window A) (hb : Sweep.Window B)
    (ha' : A ⊆ Z) (hb' : B ⊆ Z) (hf : Fit r s Z A B) :
    toll S (view j ⁻¹' Z) (view j ⁻¹' A) (view j ⁻¹' B) ≤ (256*C + 43520*b*d^2)*√s := by
  have hb₀ : 0 ≤ b := (abs_nonneg _).trans (hm.site 0 ∅)
  have hp : 0 ≤ 256*C + 43520*b*d^2 := by positivity
  have hN := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 5/8) (by norm_num : (5:ℝ)/8 < 1)).const_mul
    (s*r)
  rw [mul_zero] at hN
  obtain ⟨n,hn⟩ := (hN.eventually_le_const hd).exists
  suffices h₀ : ∀ (t : ℝ) (H : Set ℂ), 0 < t → t ≤ s → Sweep.Window H → H ⊆ Z →
      Fit r t Z H B → t*r*(5/8:ℝ)^n ≤ d → toll S (view j ⁻¹' Z) (view j ⁻¹' H) (view j ⁻¹' B) ≤ (256*C + 43520*b*d^2)*√t from
    h₀ s A hs le_rfl ha ha' hf hn
  clear hn
  induction n with
  | zero =>
    intro t H ht hu' hH hH' hh ht'
    rw [pow_zero,mul_one] at ht'
    have ha₀ := terminal he hm.site (window_view j hz) (window_view j hH)
      (window_view j hb) (preimage_mono hH') (preimage_mono hb')
    have hx := pow_le_pow_left₀ (mul_pos ht hr).le ht' 2
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (short_root ht (hu'.trans hu)) hp)
    linarith only [ha₀,mul_le_mul_of_nonneg_right (hh.area j hr ht) hb₀,
      mul_le_mul_of_nonneg_left hx (mul_nonneg hb₀ ht.le), mul_pos hc ht]
  | succ n ih =>
    intro t H ht hu' hH hH' hh ht'
    rcases le_or_gt (t*r) d with h₁|h₁
    · exact ih t H ht hu' hH hH' hh
        ((mul_le_of_le_one_right (mul_pos ht hr).le
          (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 5/8) (by norm_num))).trans h₁)
    have hu'' : t ≤ 1/65536 := (hu'.trans hu).trans (by norm_num)
    have hp := oriented_test j hr ht hu''
    have h₂ : (oriented j r t).R ≤ r/2 := by
      change t*r ≤ _
      linarith only [mul_le_mul_of_nonneg_right hu'' hr.le,hr]
    have ha₁ : (oriented j r t).e / (oriented j r t).R = 1024*t :=
      (div_eq_iff hp.width.ne').mpr (by simp only [oriented,panel]; ring)
    have h₃ := h _ hp h₁.le h₂ (ha₁.trans_le (by linarith only [hu',hu]))
    rw [ha₁,sqrt_mul (by norm_num : (0:ℝ) ≤ 1024),
      show √(1024:ℝ) = 32 by rw [show (1024:ℝ) = 32^2 by norm_num,sqrt_sq (by norm_num)]] at h₃
    obtain ⟨ht₁,ht₂⟩ := shrink ht
    have h₄ := ih _ _ ht₁ (ht₂.trans hu') (next_window hr ht hu'' hH)
      (hh.next_subset hr ht hH') (hh.step hr ht hu'')
      (by rw [pow_succ] at ht'; linarith only [ht'])
    rw [Opening.split S _ _ _ (view j ⁻¹' nextSet r t H)]
    refine (add_le_add ((hh.jump j hr ht hu'' hm.submod he hz hH hH').trans h₃) h₄).trans ?_
    have hq : √(5*t/8) ≤ (4/5)*√t := by
      apply sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      rw [mul_pow,sq_sqrt ht.le]
      linarith only [ht]
    have hc' := mul_le_mul_of_nonneg_left hq
      (by positivity : 0 ≤ 256*C + 43520*b*d^2)
    linarith only [hc',mul_nonneg hc.le (sqrt_nonneg t),
      show 0 ≤ b*d^2*√t by positivity]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap
end
