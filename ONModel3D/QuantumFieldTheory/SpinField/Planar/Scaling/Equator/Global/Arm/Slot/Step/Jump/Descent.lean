module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Nesting
import Mathlib.Tactic.Linarith

/-! # Summing the single-step payments at a curved tip

The recursive bound changes the exterior wall but leaves the
tip itself curved until each dyadic half is paid. The final step
uses single-site entropy and area. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole} {c C D : ℝ}

def fee (S : Finset Sweep.Site → ℝ) (d : Side) (p : Pole) (r l c : ℝ) :=
  residual S (cap d p r l) (area d p r l) (wall d p r l c)

theorem step (hs : Submodular S) (he : ExteriorMonotone S)
    (d : Side) (p : Pole) (hr : 0 < r) (hl : 0 < l)
    (hu : l ≤ 1/64) (hc : c ∈ Icc 0 (4*l^2*r)) :
    fee S d p r l c ≤ (layout d p r l c).reading S + fee S d p r (l/2) (l^2*r) := by
  have h := (layout_test d p hr hl hu hc).regular
  have h' := half_area d p r l
  rw [fee,fee,next_wall d p c hr hl]
  refine descend hs he h.measurable (window_cap ..) (window_cap ..)
    (window_block d p hr hl hu) (window_area ..) (window_area ..) (window_wall ..)
    (cover d p hr l)
    ((cap_area d p hr (half_pos hl) ((half_le_self hl.le).trans hu)).trans h')
    h' (block_subset d p c hr hl hu) inter_subset_left (disjoint_wall d p c hr hl)
    (disjoint_block ..) (sdiff_subset.trans inter_subset_left) ?_ ?_
  · refine disjoint_left.mpr fun z hz hg => ?_
    have hh := hz.1.2
    change (layout d p r l c).y z < (layout d p r l c).graph ((layout d p r l c).x z) at hh
    rw [layout_level] at hh
    exact not_lt_of_ge hg.2 hh
  intro z hz
  refine ⟨hz.1.1,?_⟩
  have hh := hz.1.2
  change (layout d p r l c).graph ((layout d p r l c).x z) ≤ (layout d p r l c).y z at hh
  rw [layout_level] at hh
  exact hh

theorem terminal (hb : SiteBound S b) (d : Side) (p : Pole) (hr : 0 < r)
    (hl : 0 < l) (hu : l ≤ 1/64) (ht : l*r ≤ 3*D) (c : ℝ) :
    fee S d p r l c ≤ 36*b*D^2*l := by
  have hb' : 0 ≤ b := (abs_nonneg _).trans (hb 0 ∅)
  have ha : volume.real (cap d p r l) ≤ 2*l^3*r^2 :=
    (measureReal_mono inter_subset_left (window_tip ..).bounded.measure_lt_top.ne).trans
      (tip_area d hr hl (by linarith only [hu]))
  have hg := window_wall d p r l c
  refine (le_abs_self _).trans
    ((price_bound hb (window_cap ..) ((window_area ..).sdiff (hg.union (window_cap ..)))
      hg ha).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos hl hr).le ht 2)
    (mul_nonneg hb' hl.le)]

theorem Bound.fee_le (h : Bound S C D) (hs : Submodular S) (he : ExteriorMonotone S)
    (hb : SiteBound S b) (hC : 0 < C) (hD : 0 < D) (d : Side) (p : Pole) (hr : 0 < r)
    (hl : 0 < l) (hu : l ≤ 1/64) (hc : c ∈ Icc 0 (4*l^2*r)) :
    fee S d p r l c ≤ (12*C + 36*b*D^2)*l := by
  have ht : Tendsto (fun n : ℕ => l*r*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).const_mul (l*r)
  obtain ⟨n,hn⟩ := (ht.eventually_le_const (by positivity : 0 < 3*D)).exists
  clear ht
  have hb' : 0 ≤ b := (abs_nonneg _).trans (hb 0 ∅)
  have stop {l : ℝ} (c : ℝ) (h₁ : 0 < l) (h₂ : l ≤ 1/64) (h₃ : l*r ≤ 3*D) :
      fee S d p r l c ≤ (12*C + 36*b*D^2)*l := by
    rw [add_mul]
    exact (terminal hb d p hr h₁ h₂ h₃ c).trans (le_add_of_nonneg_left (by positivity))
  induction n generalizing l c with
  | zero => exact stop c hl hu (by simpa using hn)
  | succ n ih =>
    rcases le_or_gt (l*r) (3*D) with h'|h'
    · exact stop c hl hu h'
    have hf := layout_test d p hr hl hu hc
    have h₁ : D ≤ (layout d p r l c).R := by simp only [layout,patch]; linarith only [h',hD]
    have h₂ : (layout d p r l c).e / (layout d p r l c).R ≤ 6*l := by
      apply (div_le_iff₀ hf.width).mpr
      simp only [layout,patch]
      linarith only [mul_pos (sq_pos_of_pos hl) hr]
    have h₃ : l/2*r*(1/2:ℝ)^n ≤ 3*D := by
      rw [pow_succ] at hn
      linarith only [hn]
    have h₄ : l^2*r ∈ Icc 0 (4*(l/2)^2*r) := ⟨by positivity,by exact le_of_eq (by ring)⟩
    have h₅ := ih (half_pos hl) ((half_le_self hl.le).trans hu) h₄ h₃
    have h₆ := (h _ hf h₁).trans (mul_le_mul_of_nonneg_left h₂ hC.le)
    refine (step hs he d p hr hl hu hc).trans ((add_le_add h₆ h₅).trans ?_)
    linarith only [show 0 ≤ b*D^2*l by positivity]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump
end
