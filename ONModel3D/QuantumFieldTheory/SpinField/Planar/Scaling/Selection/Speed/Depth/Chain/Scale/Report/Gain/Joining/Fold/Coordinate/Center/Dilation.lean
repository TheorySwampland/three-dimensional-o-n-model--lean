module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Shrink
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Statement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Apply the unmodified centered estimate only at contracted interpolation nodes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open UniqueCFT.Report (Law)
open Marginal
open scoped Classical

variable {Ω I : Type} [Fintype Ω] {k : ℕ}
    {f W : Ω → Direction} {F V : ℝ → Ω → Direction}

open Reference
open Meet.Taylor (table)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extract)
open Actual.Update (Layers)
open Actual.Jet (Laws)

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {q : Letters A}
    {N M s v i : ℕ} {U : Reference.Expansion ℕ A X} {x : X}
    {q₀ : ℕ → ℕ → Letters A} {κ : ℝ} {S : ℕ → ℕ}
    {hκ : 0 < κ} {hq₀ : ∀ s i, Lower (q₀ s i) κ} {G : Laws A X S}
    {hM : M ≤ S v} {γ : ℝ → X}

variable {r : ℕ} {δ a : ℝ} {H : ℕ → Layers A} {Y : ℝ → ℕ → Layers A}
    {hq : ∀ S y, 0 < entries q S y}

theorem scaled_price {b : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (j : ℕ)
    (hD : 0 ≤ b) :
    (1+|a*j|)^k * b ≤ (1+|(j:ℝ)|)^k * b := by
  rw [abs_mul,abs_of_pos ha]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity)
      (add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) ha') _) k) hD

set_option maxHeartbeats 1200000 in
theorem dilated
    (hs : Signed U s x k (fun t => Advance.panel_read hκ hq₀ G v (γ t) i hM))
    (hw : ∀ y : Word A M, Grade.linked k
        (energySeries H M y,fun t => energySeries (Y t) M y))
    (ha : 0 < a) (ha' : a ≤ 1)
    (ht : ∀ n ≤ k, ∀ j : ℕ, j ≤ k^2 →
      Ticket q hq M (Advance.panel_read hκ hq₀ G v (γ (a*j)) i hM) (Y (a*j)) n r δ)
    {E : ℝ} (he : fee k*δ ≤ a^k * E) :
    Shift.Centered q hq U s k x M H r E := by
  intro D hD g hg p
  have hl := shrink_link (panel_link hq (γ := γ) hs (test_link hq hw g)) a
  have hr := extract_price (D := D) (δ := δ) hl (fun n hn j hj =>
    ht n hn j hj _ (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))) hD) _
      ((bounded hg hn (a*j)).mono (scaled_price ha ha' j (zero_le_one.trans hD))))
  rw [coeff_rescale,abs_mul,abs_pow,abs_of_pos ha] at hr
  apply le_of_mul_le_mul_left _ (pow_pos ha k)
  refine hr.trans ((mul_le_mul_of_nonneg_left he (zero_le_one.trans hD)).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center
end
