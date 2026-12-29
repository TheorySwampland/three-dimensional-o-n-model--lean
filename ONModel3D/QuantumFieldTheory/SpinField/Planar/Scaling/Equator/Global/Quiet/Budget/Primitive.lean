module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! The local differential inequality controls the total nonnegative
charge between every two late observations on the same table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open Set MeasureTheory Filter
open scoped Topology

structure Budget (M R : ℕ → ℝ → ℝ) (T e : ℕ → ℝ) (c : ℝ) : Prop where
  pos : 0 < c
  nonneg : ∀ k s, 0 ≤ R k s
  continuous : ∀ k, Continuous (R k)
  bound : ∀ᶠ j in atTop, ∀ u v, T j ≤ u → u ≤ v →
    c * (∫ s in u..v, R j s) ≤ M j v - M j u + e j * (v-u)

variable {M R : ℕ → ℝ → ℝ} {T e L t : ℕ → ℝ} {c q C a b : ℝ} {k : ℕ → ℕ}

theorem Budget.of_deriv (hc : 0 < c) (hR : ∀ k s, 0 ≤ R k s)
    (hcont : ∀ k, Continuous (R k))
    (hd : ∀ᶠ j in atTop, ∀ s ≥ T j, ∃ d, HasDerivAt (M j) d s ∧ c*R j s ≤ d+e j) :
    Budget M R T e c := by
  refine ⟨hc,hR,hcont,?_⟩
  filter_upwards [hd] with j hj u v hu huv
  let F (r : ℝ) := M j r + e j * r - c * (∫ s in u..r, R j s)
  have hf (r : ℝ) (hr : r ∈ Icc u v) : ∃ d, HasDerivAt F d r ∧ 0 ≤ d := by
    obtain ⟨d,hd',he⟩ := hj r (hu.trans hr.1)
    have hi := intervalIntegral.integral_hasDerivAt_right ((hcont j).intervalIntegrable u r)
      ((hcont j).stronglyMeasurableAtFilter _ _) (hcont j).continuousAt
    exact ⟨_,(hd'.add ((hasDerivAt_id' r).const_mul (e j))).sub (hi.const_mul c),
      sub_nonneg.mpr (by simpa only [mul_one] using he)⟩
  have hm : MonotoneOn F (Icc u v) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun r hr => (hf r hr).choose_spec.1.continuousAt.continuousWithinAt)
      (fun r hr => (hf r (interior_subset hr)).choose_spec.1.differentiableAt.differentiableWithinAt)
    intro r hr
    obtain ⟨d,hf',hn⟩ := hf r (interior_subset hr)
    rw [hf'.deriv]
    exact hn
  have he := hm (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv
  simp only [F,intervalIntegral.integral_same,mul_zero] at he
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
end
