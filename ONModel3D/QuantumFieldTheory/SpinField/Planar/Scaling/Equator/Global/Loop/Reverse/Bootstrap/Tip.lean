module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Bootstrap.Local
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Each child frame has half the tangential scale. A square-root bound
on thin steps pays for both tips by a convergent geometric sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step Arm.Slot.Step.Jump
open Arm.Buffer

variable {S : Finset Sweep.Site → ℝ} {b r l c C D L : ℝ}

private theorem tip_fee (h : ∀ F : Frame, Jump.Test F → D ≤ F.R → F.R ≤ L →
      F.e/F.R ≤ 1/15000 → F.reading S ≤ C * √(F.e/F.R))
    (hs : Submodular S) (he : ExteriorMonotone S) (hb : SiteBound S b)
    (hC : 0 < C) (hD : 0 < D) (d : Side) (p : Pole)
    (hr : 0 < r) (hl : 0 < l) (hu : l ≤ 1/90000) (hL : l*r ≤ L)
    (hc : c ∈ Icc 0 (4*l^2*r)) :
    fee S d p r l c ≤ (16*C + 36*b*D^2)*√l := by
  let K := 16*C + 36*b*D^2
  have hu₀ : l ≤ 1/64 := hu.trans (by norm_num)
  have hb' : 0 ≤ b := (abs_nonneg _).trans (hb 0 ∅)
  have hn : Tendsto (fun n : ℕ => l*(1/2:ℝ)^n*r) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).const_mul l).mul_const r
  have good (a : ℝ) (ha : 0 < a) (ht : a ≤ l) (hd : a*r ≤ 3*D)
      (t : ℝ) : fee S d p r a t ≤ K*√a := by
    have h₁ : a ≤ √a := by
      exact (le_sqrt ha.le ha.le).mpr (by rw [sq]; exact mul_le_of_le_one_right ha.le (by linarith only [ht,hu]))
    unfold K
    rw [add_mul]
    exact (terminal hb d p hr ha (ht.trans hu₀) hd t).trans
      ((mul_le_mul_of_nonneg_left h₁ (by positivity)).trans
        (le_add_of_nonneg_left (by positivity)))
  obtain ⟨n,hₙ⟩ := (hn.eventually_le_const (by positivity : 0 < 3*D)).exists
  suffices h' : ∀ (a t : ℝ), 0 < a → a ≤ l → t ∈ Icc 0 (4*a^2*r) →
      a*(1/2:ℝ)^n*r ≤ 3*D → fee S d p r a t ≤ K*√a from h' l c hl le_rfl hc hₙ
  clear hₙ
  induction n with
  | zero => exact fun a t ha ht _ h' => good a ha ht (by simpa using h') t
  | succ n ih =>
    intro a t ha ht h' hn'
    rcases le_or_gt (a*r) (3*D) with h₀|h₀
    · exact good a ha ht h₀ t
    have hx := ht.trans hu₀
    have hf := layout_test d p hr ha hx h'
    have h₁ : D ≤ (layout d p r a t).R := by simp only [layout,patch]; linarith only [h₀,hD]
    have h₂ : (layout d p r a t).R ≤ L := by
      simp only [layout,patch]
      linarith only [mul_le_mul_of_nonneg_right ht hr.le,hL,mul_pos ha hr]
    have h₃ : (layout d p r a t).e / (layout d p r a t).R ≤ 6*a := by
      apply (div_le_iff₀ hf.width).mpr
      simp only [layout,patch]
      linarith only [mul_pos (sq_pos_of_pos ha) hr]
    have h₄ : (layout d p r a t).reading S ≤ C*(3*√a) := by
      refine (h _ hf h₁ h₂ (by linarith only [h₃,ht,hu])).trans
        (mul_le_mul_of_nonneg_left ?_ hC.le)
      rw [sqrt_le_iff]
      refine ⟨by positivity,?_⟩
      rw [mul_pow,sq_sqrt ha.le]
      linarith only [h₃,ha]
    have h₅ := ih (a/2) (a^2*r) (half_pos ha) ((half_le_self ha.le).trans ht)
      ⟨by positivity,by exact le_of_eq (by ring)⟩ (by rw [pow_succ] at hn'; linarith only [hn'])
    refine (step hs he d p hr ha hx h').trans ((add_le_add h₄ h₅).trans ?_)
    have h₆ : √(a/2) ≤ 3/4 * √a := by
      rw [sqrt_le_iff,mul_pow,sq_sqrt ha.le]
      exact ⟨by positivity,by linarith only [ha]⟩
    have h₇ := mul_le_mul_of_nonneg_left h₆ (show 0 ≤ K by unfold K; positivity)
    unfold K at h₇ ⊢
    linarith only [h₇,show 0 ≤ b*D^2*√a by positivity,show 0 ≤ C*√a by positivity]

private theorem tip_cost (h : ∀ F : Frame, Jump.Test F → D ≤ F.R → F.R ≤ L →
      F.e/F.R ≤ 1/15000 → F.reading S ≤ C * √(F.e/F.R))
    (hs : Submodular S) (he : ExteriorMonotone S)
    (hb : SiteBound S b) (hC : 0 < C) (hD : 0 < D) (d : Side) (hr : 0 < r)
    (hl : 0 < l) (hu : l ≤ 1/90000) (hL : l*r ≤ L) :
    Arm.Slot.Step.cost S d r l ≤ 2*(16*C + 36*b*D^2)*√l := by
  have hu₀ : l ≤ 1/64 := hu.trans (by norm_num)
  have ht (p : Pole) := (initial_le hs d p hr hl hu₀).trans
    (tip_fee h hs he hb hC hD d p hr hl hu hL ⟨le_rfl,by positivity⟩)
  rw [Arm.Slot.Step.cost,cover_tip d hr hl hu₀]
  refine (union_le hs (Jump.window_cap ..) (Jump.window_cap ..) (window_base ..) (window_outer _)
    ?_ ?_ ?_).trans ?_
  · exact disjoint_left.mpr fun _ h₁ h₂ =>
      not_lt_of_ge (le_of_lt (show (0:ℝ) < _ from h₁.2)) (neg_pos.mp h₂.2)
  · rw [← cover_tip d hr hl hu₀]
    exact apart d hr hl
  · rw [← cover_tip d hr hl hu₀]
    exact apart_outer fun _ hx => (mem_tip.mp hx).1
  linarith only [ht .north,ht .south]

theorem tip (h : ∀ F : Frame, Jump.Test F → D ≤ F.R → F.R ≤ L →
      F.e/F.R ≤ 1/15000 → F.reading S ≤ C * √(F.e/F.R))
    (hs : Submodular S) (he : ExteriorMonotone S)
    (hb : SiteBound S b) (hC : 0 < C) (hD : 0 < D) (hr : 0 < r)
    (hl : 0 < l) (hu : l ≤ 1/90000) (hL : l*r ≤ L) :
    west S r l + east S r l ≤ (1000000*C + 1000000*b*D^2)*√l := by
  change Arm.Slot.Step.cost S .west r l + Arm.Slot.Step.cost S .east r l ≤ _
  have hb' : 0 ≤ b := (abs_nonneg _).trans (hb 0 ∅)
  linarith only [tip_cost h hs he hb hC hD .west hr hl hu hL,
    tip_cost h hs he hb hC hD .east hr hl hu hL,show 0 ≤ C*√l by positivity,
    show 0 ≤ b*D^2*√l by positivity]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap
end
