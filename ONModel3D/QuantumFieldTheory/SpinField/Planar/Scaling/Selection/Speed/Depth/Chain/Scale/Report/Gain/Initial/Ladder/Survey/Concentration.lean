module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Survey.Quiet
public import UniqueCFT.Lattice.Report.Energy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! For each spin configuration the main lookup fluctuates
little around its value at the conditional means. Squared coefficients
are summed before taking absolute errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Survey

open MeasureTheory StatisticalMechanics Filter Finset
open Critical (RealTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Recovery.Layer.Band.Tree (grouped)
open Recovery.Layer.Match.Draw (precision expected sample signals variance
  variation Stable norm_sub_le_sum eventually_cost)
open Recovery.Layer.Match.Stair (multiplier multiplier_bound allowance_nonneg weights)
open Recovery.Letter Recovery.Letter.Restart
open UniqueCFT.Report (Law)
open scoped Classical

variable {A B I J : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
    {ν : State} {α C L δ : ℝ} {m : ℕ}

private theorem one_row {X : Type} [Fintype X] [DecidableEq X]
    (p : X → Law A) (w : X → ℝ) (f : A → ℝ)
    (hf : ∀ a, |f a| ≤ 1) (hδ : 0 < δ) (hw : 8 * (∑ x, w x^2) ≤ δ^2) :
    (Law.array p).mean (fun a => |Recovery.Layer.Match.Draw.sample f w a - expected p f w|) ≤ δ := by
  have h := (Law.array p).square_mean_le (fun a => |Recovery.Layer.Match.Draw.sample f w a - expected p f w|)
  simp only [sq_abs] at h
  have hx := h.trans (Recovery.Layer.Match.Draw.variance p f w hf)
  have h₀ := sum_nonneg (s := univ) fun x _ => sq_nonneg (w x)
  exact le_trans (le_abs_self _) ((sq_le_sq.mp (hx.trans (by linarith only [hw,h₀]))).trans_eq
    (abs_of_pos hδ))

theorem concentrate {D : (I → ℝ) → Law B} (hD : Stable D L)
    (p : ↥(box m) → Law A) (z : ℝ) (w : I → Site → ℝ) (j : I → Fin 2) (H : Fin 2 → A → ℝ)
    (hb : ∀ k a, |H k a| ≤ 1) (hδ : 0 < δ)
    (hw : ∀ k, 8 * (∑ d : ↥(box m), (w k d.val * z)^2) ≤ δ^2) :
    ∃ q : Law B, (Law.array p).mean (fun a => variation (D (signals m H z w j a)) q)
      ≤ L * (Fintype.card I * δ) := by
  let y (k : I) := expected p (H (j k)) fun d => w k d.val * z
  let X := signals m H z w j
  refine ⟨D y, ((Law.array p).mean_mono (g := fun a => L * ∑ k, |X a k - y k|)
    fun a => (hD.bound _ _).trans (mul_le_mul_of_nonneg_left
      (norm_sub_le_sum (X a) y) hD.nonneg)).trans ?_⟩
  rw [Law.mean_const_mul,Law.mean_sum _ _ (fun k a => |X a k - y k|)]
  refine mul_le_mul_of_nonneg_left ?_ hD.nonneg
  refine (sum_le_card_nsmul _ _ δ fun k _ =>
    one_row p _ (H (j k)) (hb _) hδ (hw k)).trans_eq ?_
  rw [card_univ,nsmul_eq_mul]

theorem quiet {D : (Tag.Slot I J → ℝ) → Law (A × Tag.Bits)}
    (hg : Growth ν α C) (hD : Stable D L) (ψ : RealTest) (f : I → RealTest)
    (g : J → RealTest) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {l : ℕ} {z : ℝ} (P : Sensor (A × Tag.Bits) 0 l),
      1 ≤ l → |multiplier ν n l z| ≤ 2 →
      Quiet δ (grouped P n) (Lookup.update ψ f g n z D 0) := by
  obtain ⟨ξ,hξ,hc⟩ := Recovery.Layer.Match.Draw.precision (Tag.Slot I J) hD.nonneg hδ
  obtain ⟨W,hw⟩ := weights (Tag.menu ψ f) g
  filter_upwards [eventually_cost hg W (allowance_nonneg C 2) (pow_pos hξ 2)] with n hn
  intro l z P hl hz σ i
  let p (d : ↥(box n)) := P.read σ (Recovery.Layer.Band.Tree.child n i d)
  obtain ⟨q,hq⟩ := concentrate hD p z (Mask.coefficient n (Tag.menu ψ f) g)
    (Recovery.Layer.Match.Stair.color J Prod.snd) Tag.mark
    (fun _ _ => (Tag.abs_mark ..).le) hξ (fun k =>
      hn hl (multiplier_bound hg hl hz) (w := Mask.coefficient n (Tag.menu ψ f) g k)
        (fun x hx => by
          unfold Mask.coefficient Mask.weight
          split
          · exact abs_zero.trans_le ((abs_nonneg _).trans (hw n k x hx))
          exact hw n k x hx))
  exact ⟨q,hq.trans hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Survey
end
