module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel.Approximate

/-! Killed kernels for every measurable rate that is bounded with bounded support. The difference of two killed kernels is at most two free steps through the difference of the rates, hence almost sure approximation of the rate will give pointwise convergence of the kernels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

variable {U : Space → ℝ≥0∞} {w W : Space → ℝ≥0∞} {A B : Space → Space → ℝ≥0∞} {x y z : Space}
  {M : ℝ≥0∞} {t : ℝ}

/-- The distance of two rates. -/
def gap (w W : Space → ℝ≥0∞) (z : Space) : ℝ≥0∞ := (w z - W z) + (W z - w z)

theorem gap_measurable (hw : Measurable w) (hW : Measurable W) : Measurable (gap w W) :=
  (hw.sub hW).add (hW.sub hw)

theorem comp_add_rate {a b : Space → ℝ≥0∞} (ha : Measurable a)
    (hA : Measurable (Function.uncurry A)) (hB : Measurable (Function.uncurry B)) (x y : Space) :
    comp (fun z => a z + b z) A B x y = comp a A B x y + comp b A B x y := by
  unfold comp
  rw [← lintegral_add_left (link_measurable ha hA hB x y)]
  exact lintegral_congr fun z => by ring

/-- Two killed kernels differ by at most two free steps through the difference of the rates. -/
theorem Killed.compare (h : Green U) {s : Space → ℝ≥0∞} {C : Space → Space → ℝ≥0∞}
    (hA : Killed U w A) (hB : Killed U W B) (hC : Killed U s C) (hw : Measurable w)
    (hW : Measurable W) (hs : Measurable s) (h₁ : ∀ z, w z ≤ s z) (h₂ : ∀ z, W z ≤ s z)
    {q : Space → ℝ≥0∞} (hq : ∀ z, s z - w z ≤ q z) (x y : Space) :
    A x y ≤ B x y + comp q (free U) (free U) x y := by
  rw [hA.resolvent h hC hw hs h₁]
  exact add_le_add (hB.antitone h hC hW hs h₂ x y)
    (comp_mono hq (fun z => hC.le x z) fun z => hA.le z y)

theorem Test.max {v u : Space → ℝ} (hv : Test v) (hu : Test u) : Test fun z => max (v z) (u z) := by
  refine ⟨hv.continuous.max hu.continuous,?_,fun z => (hv.nonneg z).trans (le_max_left _ _)⟩
  refine (hv.compact.isCompact.union hu.compact.isCompact).of_isClosed_subset
    (isClosed_tsupport _) (closure_minimal (fun z hz => ?_)
      ((isClosed_tsupport _).union (isClosed_tsupport _)))
  by_contra hn
  rw [mem_union,not_or] at hn
  exact hz (by simp [image_eq_zero_of_notMem_tsupport hn.1,image_eq_zero_of_notMem_tsupport hn.2])

theorem gap_step (a b c : ℝ≥0∞) : max a b - a ≤ (a-c+(c-a)) + (b-c+(c-b)) := by
  rcases le_total a b with hab|hab
  · rw [max_eq_right hab]
    refine tsub_le_iff_right.mpr ?_
    have h₁ : b ≤ (b-c) + ((c-a) + a) :=
      le_tsub_add.trans (add_le_add le_rfl le_tsub_add)
    have h₂ : (b-c) + ((c-a) + a) = ((c-a)+(b-c)) + a := by ring
    exact h₁.trans (h₂.trans_le (add_le_add (add_le_add le_add_self le_self_add) le_rfl))
  · rw [max_eq_left hab,tsub_self]; exact zero_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel
end
