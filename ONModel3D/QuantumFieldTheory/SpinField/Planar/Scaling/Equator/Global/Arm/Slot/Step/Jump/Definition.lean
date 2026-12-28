module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Apron
import Mathlib.Tactic.Linarith

/-! # A single step in the middle of a graph band

The graph is flat on the two margins. Its discontinuity is
fixed at two thirds of the half width, and its height is at most
four times the band thickness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole} {c C D : ℝ}

structure Test (F : Frame) : Prop where
  width : 0 < F.R
  positive : 0 < F.e
  thin : F.e ≤ F.R / 8
  graph : ∃ s : ℝ, |s| ≤ 4*F.e ∧ ∀ x, F.graph x = if x < 2*F.R/3 then 0 else s

def Bound (S : Finset Sweep.Site → ℝ) (C D : ℝ) : Prop :=
  ∀ F : Frame, Test F → D ≤ F.R → F.reading S ≤ C*(F.e/F.R)

variable {F : Frame}

theorem Test.regular (h : Test F) : F.Regular (F.e/F.R) := by
  have hw := h.width
  have hh := div_pos h.positive hw
  have ht := h.thin
  obtain ⟨s,hs,hg⟩ := h.graph
  refine ⟨hw,h.positive,(div_mul_cancel₀ _ hw.ne').ge,
    (div_le_iff₀ hw).mpr (by linarith only [ht]),?_,?_,
    Apron.flat _ hh ?_,Apron.flat _ hh ?_⟩
  · rw [funext hg]
    exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  · intro x _
    rw [hg]
    split_ifs
    · rw [abs_zero]; positivity
    linarith only [hs,ht]
  · intro x hx
    have ht' : x < 2*F.R/3 := by linarith only [hx.2,hw]
    refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht'] with y hy
    exact (hg y).trans (ite_eq_left hy)
  intro x hx
  have ht' : 2*F.R/3 < x := by linarith only [hx.1,hw]
  refine (hasDerivAt_const x s).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht'] with y hy
  exact (hg y).trans (ite_eq_right (not_lt_of_ge (le_of_lt hy)))

theorem of_regular (h : ∀ (F : Frame) (a : ℝ), F.Regular a → D ≤ F.R → F.reading S ≤ C*a) :
    Bound S C D := fun _ ht => h _ _ ht.regular

theorem board_test {N a : ℝ} (hN : 0 < N) (ha : 0 < a) (hl : a/N ≤ 1/1024)
    (hc : c ∈ Icc 0 (4*Apron.gap N a)) : Test (Apron.board N a c) := by
  have h := Apron.board_regular hN ha hl hc
  refine ⟨h.width,h.positive,h.thin.trans ?_,c,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right h.small h.width.le]
  · rw [abs_of_nonneg hc.1]
    exact hc.2
  intro x
  simp only [Apron.board,Apron.roof]
  simp only [show x + 3*a/4 < a ↔ x < 2*(3*a/8)/3 by constructor <;> intro h' <;>
    linarith only [h']]
  congr 1

theorem Bound.apron (h : Bound S C D) (hs : Submodular S) (he : ExteriorMonotone S)
    (hb : SiteBound S b) (hC : 0 < C) (hD : 0 < D)
    {N L r₁ r₂ : ℝ} (hN : 0 < N) (hL : 0 < L) (hl : L/N ≤ 1/1024)
    (hr₁ : N ≤ r₁) (hr₂ : N ≤ r₂) :
    charge S (Apron.W N L) (Apron.tube' r₁ L)
      (Apron.tube' r₂ L \ Apron.tube' r₁ L) ≤
      (256*C + 1440*b*D^2) * (L/N) := by
  refine Apron.bound_of_board hs he hb hC hD ?_ hN hL hl (Apron.initial hN hL hl hr₁ hr₂)
  intro a s ha hu hd hc
  have h' := Apron.board_regular hN ha hu hc
  exact (h _ (board_test hN ha hu hc) hd).trans
    (mul_le_mul_of_nonneg_left ((div_le_iff₀ h'.width).mpr h'.thin) hC.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump
end
