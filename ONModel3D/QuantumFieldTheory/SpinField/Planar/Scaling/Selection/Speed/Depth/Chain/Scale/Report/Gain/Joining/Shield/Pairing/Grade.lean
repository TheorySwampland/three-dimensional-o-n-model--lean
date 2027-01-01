module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Velocity

/-! On a graph of bounded grade only the same grades of a reading
are charged. Truncation does not require any bound on the other entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Pairing

open Network Network.Flow
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start

variable {κ : Type} {F : Frame κ} {u r B b : ℝ} {X : Finset Site}
    {η θ : Wide} {l k n : ℕ}
    {D : Insertion F u r X η θ B} {T : Insertion.Reading F u r X}

theorem graded {μ : N (Token F u r X)} (hm : μ ∈ grade F u r X l)
    {f : Table.Map (Token F u r X)} (hb : 0 ≤ b)
    (hf : ∀ w, (tag w).card ≤ l → |f w| ≤ b) :
    |N.eval _ μ f| ≤ b * ‖μ‖ := by
  let S := {w : Token F u r X | (tag w).card ≤ l}
  have hs : MeasurableSet S := measurable_tag (Set.to_countable
    {Y : Finset Site | Y.card ≤ l}).measurableSet
  have h : ∀ w, ‖S.indicator f w‖ ≤ b := by
    intro w
    by_cases hw : w ∈ S
    · rw [Set.indicator_of_mem hw,Real.norm_eq_abs]
      exact hf w hw
    rw [Set.indicator_of_notMem hw,norm_zero]
    exact hb
  let g := Table.ofBound _ ((Table.measurable f).indicator hs) b h
  have hg : ‖g‖ ≤ b := (Table.norm_le hb).mpr h
  have he : N.eval _ μ f = N.eval _ μ g := by
    rw [← sub_eq_zero,← map_sub]
    apply hm
    intro w hw
    change f w - S.indicator f w = 0
    rw [Set.indicator_of_mem (show w ∈ S from hw),sub_self]
  rw [he,← Real.norm_eq_abs,mul_comm]
  exact (N.norm_pair μ g).trans (mul_le_mul_of_nonneg_left hg (norm_nonneg _))

theorem grade_cost {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) (hb : 0 ≤ b)
    (ht : ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ w,
      |T a 0 w| ≤ b * (δ⁻¹)^(tag w).card)
    (D : Insertion F u r X η θ B) (n k : ℕ) (μ : N (Token F u r X))
    (hm : μ ∈ grade F u r X l) :
    |D.evaluate T n k 0 μ| ≤ (b * (δ⁻¹)^l) * ‖μ‖ := by
  have hh := (one_le_inv₀ hd).mpr hu
  exact graded hm (mul_nonneg hb (pow_nonneg (zero_le_one.trans hh) _))
    (fun w hw => (ht _ (width_lower D.room _ _) (width_upper D.room _ _) w).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh hw) hb))

end Pairing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
