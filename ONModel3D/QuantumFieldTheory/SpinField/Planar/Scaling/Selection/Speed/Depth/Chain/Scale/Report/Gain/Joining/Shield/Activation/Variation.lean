module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Empty
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Read the unmodified history through the empty seed. Subtracting
the constant coefficient before summation leaves one factor of the
real step times the size of the observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site} {k l n : ℕ}

variable {D : Record F W η θ B X} {T : Record.Reading W} {δ b : ℝ}

namespace Record

open UniqueCFT.Report (Law)
open Pairing (Realized exponent)
open Acceleration.Support (Fiber Carrier)
open Real (exp)

variable {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law Z}
    {q : Law (I → Z)} {c t : ℝ} {g : (I → Z) → ℝ}

open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)

theorem exponent_range (F : Frame κ) (ha : 0 < η.val) (hc : 0 < c) :
    exponent F η c ∈ Set.Ioo (0:ℝ) 1 := by
  have hm : markPrice F.ratio.val ≤ 1 :=
    (mul_le_of_le_one_right (pow_nonneg (inv_pos.mpr F.ratio.property).le _)
      (Real.exp_le_one_iff.mpr (by norm_num))).trans
        (pow_le_one₀ (inv_pos.mpr F.ratio.property).le (inv_le_one_of_one_le₀ F.ratio_ge))
  have hb : 0 < Pairing.rate F c :=
    sub_pos.mpr ((Real.log_nonpos (markPrice_pos F.ratio.property).le hm).trans_lt hc)
  exact ⟨div_pos ha (add_pos ha hb),(div_lt_one (add_pos ha hb)).mpr
    (lt_add_of_pos_right _ hb)⟩

def error (θ : Wide) (C t : ℝ) (n : ℕ) :=
  8 * exp θ.val * (C * ((n:ℝ)+1)) * |t| * exp (2*C*|t| *↑(n+1:ℕ))

theorem Test.change (h : D.Test T c μ Q g) (hq : Base μ Q q δ)
    (hg : ∀ i, g i ∈ Set.Icc 0 1)
    {w : W} (hw : D.used w = 0) (he : D.graph w = empty)
    (hn : X.card ≤ n) (hc : exp (2*charge B δ η θ*|t|) ≤ 3/2) {z : ℝ}
    (hs : HasSum (fun k => N.eval W (vacuum θ w) (T θ k) * t^k) z) :
    |z - q.mean g| ≤ error θ (charge B δ η θ) t n * (q.mean g)^(exponent F η c) := by
  have hm := q.mean_nonneg (fun i => (hg i).1)
  have hd := charge_nonneg D hq.positive
  let P := (q.mean g)^(exponent F η c)
  have hp : 0 ≤ P := Real.rpow_nonneg hm _
  have ht (k : ℕ) : |N.eval W (vacuum θ w) (T θ k)| ≤
      2 * P * exp θ.val * coefficient (charge B δ η θ) n k := by
    have hh := h.estimate hq hg _ (vacuum_mem hw) hn k
    rw [pow_zero,mul_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (vacuum_bound θ w) (by positivity)) (by unfold coefficient; positivity))
  conv_lhs => rw [← h.origin hq hw he]
  exact (variation hd (b := 2 * P * exp θ.val) (by positivity) hc hs ht).trans_eq (by unfold error P; ring)

theorem difference (hq : Base μ Q q δ) {p : Law (I → Z)}
    {w : W} (hw : D.used w = 0) (he : D.graph w = empty)
    (hn : X.card ≤ n) (hc : exp (2*charge B δ η θ*|t|) ≤ 3/2)
    (hs : ∀ g : (I → Z) → ℝ, (∀ i, g i ∈ Set.Icc 0 1) →
      ∃ T : Reading W, D.Test T c μ Q g ∧
      HasSum (fun k => N.eval W (vacuum θ w) (T θ k) * t^k) (p.mean g)) :
    Difference p q (error θ (charge B δ η θ) t n) (exponent F η c) := by
  intro g hg
  obtain ⟨T,ht,hs⟩ := hs g hg
  exact ht.change hq hg hw he hn hc hs

end Record

end Activation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
