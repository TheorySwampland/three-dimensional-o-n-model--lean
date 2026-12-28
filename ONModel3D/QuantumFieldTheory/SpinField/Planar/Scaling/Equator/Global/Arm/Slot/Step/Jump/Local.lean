module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! # Only smaller frames enter a given tangency

If a single step has been paid up to scale L then both tip
prices are controlled whenever the starting tangential width is at
most L. Every subsequent observation has strictly smaller width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole} {c C D : ℝ}

variable {L : ℝ}

def BoundTo (S : Finset Sweep.Site → ℝ) (C D L : ℝ) : Prop :=
  ∀ F : Frame, Test F → D ≤ F.R → F.R ≤ L → F.reading S ≤ C*(F.e/F.R)

theorem Bound.to_local (h : Bound S C D) (L : ℝ) : BoundTo S C D L :=
  fun F hf hd _ => h F hf hd

theorem BoundTo.fee_le (h : BoundTo S C D L) (hs : Submodular S) (he : ExteriorMonotone S)
    (hb : SiteBound S b) (hC : 0 < C) (hD : 0 < D) (d : Side) (p : Pole) (hr : 0 < r)
    (hl : 0 < l) (hu : l ≤ 1/64) (hL : l*r ≤ L) (hc : c ∈ Icc 0 (4*l^2*r)) :
    fee S d p r l c ≤ (12*C + 36*b*D^2)*l := by
  let K := 12*C + 36*b*D^2
  have hb' : 0 ≤ b := (abs_nonneg _).trans (hb 0 ∅)
  have hn : Tendsto (fun n : ℕ => l*(1/2:ℝ)^n*r) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).const_mul l).mul_const r
  have good (a : ℝ) (ha : 0 < a) (ht : a ≤ l) (hd : a*r ≤ 3*D)
      (t : ℝ) : fee S d p r a t ≤ K*a := by
    unfold K
    rw [add_mul]
    exact (terminal hb d p hr ha (ht.trans hu) hd t).trans
      (le_add_of_nonneg_left (by positivity))
  obtain ⟨n,hₙ⟩ := (hn.eventually_le_const (by positivity : 0 < 3*D)).exists
  suffices h' : ∀ (a t : ℝ), 0 < a → a ≤ l → t ∈ Icc 0 (4*a^2*r) →
      a*(1/2:ℝ)^n*r ≤ 3*D → fee S d p r a t ≤ K*a from h' l c hl le_rfl hc hₙ
  clear hₙ
  induction n with
  | zero => exact fun a t ha ht _ h' => good a ha ht (by simpa using h') t
  | succ n ih =>
    intro a t ha ht h' hn'
    rcases le_or_gt (a*r) (3*D) with h₀|h₀
    · exact good a ha ht h₀ t
    have hf := layout_test d p hr ha (ht.trans hu) h'
    have h₁ : D ≤ (layout d p r a t).R := by simp only [layout,patch]; linarith only [h₀,hD]
    have h₂ : (layout d p r a t).R ≤ L := by
      simp only [layout,patch]
      linarith only [mul_le_mul_of_nonneg_right ht hr.le,hL,mul_pos ha hr]
    have h₃ : (layout d p r a t).e / (layout d p r a t).R ≤ 6*a := by
      apply (div_le_iff₀ hf.width).mpr
      simp only [layout,patch]
      linarith only [mul_pos (sq_pos_of_pos ha) hr]
    have h₄ := (h _ hf h₁ h₂).trans (mul_le_mul_of_nonneg_left h₃ hC.le)
    have h₅ := ih (a/2) (a^2*r) (half_pos ha) ((half_le_self ha.le).trans ht)
      ⟨by positivity,by exact le_of_eq (by ring)⟩ (by rw [pow_succ] at hn'; linarith only [hn'])
    refine (step hs he d p hr ha (ht.trans hu) h').trans ((add_le_add h₄ h₅).trans ?_)
    unfold K
    linarith only [show 0 ≤ b*D^2*a by positivity]

theorem BoundTo.cost_le (h : BoundTo S C D L) (hs : Submodular S) (he : ExteriorMonotone S)
    (hb : SiteBound S b) (hC : 0 < C) (hD : 0 < D) (d : Side) (hr : 0 < r)
    (hl : 0 < l) (hu : l ≤ 1/64) (hL : l*r ≤ L) :
    cost S d r l ≤ 2*(12*C + 36*b*D^2)*l := by
  have ht (p : Pole) := (initial_le hs d p hr hl hu).trans
    (h.fee_le hs he hb hC hD d p hr hl hu hL ⟨le_rfl,by positivity⟩)
  rw [cost,cover_tip d hr hl hu]
  refine (union_le hs (window_cap ..) (window_cap ..) (window_base ..) (window_outer _)
    ?_ ?_ ?_).trans ?_
  · exact disjoint_left.mpr fun _ h₁ h₂ =>
      not_lt_of_ge (le_of_lt (show (0:ℝ) < _ from h₁.2)) (neg_pos.mp h₂.2)
  · rw [← cover_tip d hr hl hu]
    exact apart d hr hl
  · rw [← cover_tip d hr hl hu]
    exact apart_outer fun _ hx => (mem_tip.mp hx).1
  linarith only [ht .north,ht .south]

theorem BoundTo.pair_le (h : BoundTo S C D L) (hs : Submodular S) (he : ExteriorMonotone S)
    (hb : SiteBound S b) (hC : 0 < C) (hD : 0 < D) (hr : 0 < r)
    (hl : 0 < l) (hu : l ≤ 1/64) (hL : l*r ≤ L) :
    west S r l + east S r l ≤ 4*(12*C + 36*b*D^2)*l := by
  change cost S .west r l + cost S .east r l ≤ _
  linarith only [h.cost_le hs he hb hC hD .west hr hl hu hL,
    h.cost_le hs he hb hC hD .east hr hl hu hL]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump
end
