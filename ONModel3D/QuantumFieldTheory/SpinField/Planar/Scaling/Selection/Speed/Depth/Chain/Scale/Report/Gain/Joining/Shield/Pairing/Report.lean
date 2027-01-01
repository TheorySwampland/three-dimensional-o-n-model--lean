module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Pairing.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Pairing.Chart

/-! Use the activated sites recorded on a token to pay for the
external test at the real base point. The representative is required
only at this width and for this one graph. -/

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

open MeasureTheory Network.Diagram Precision.Forest
open UniqueCFT.Report (Law)

variable {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law Z}
    {q : Law (I → Z)} {c δ : ℝ} {g : (I → Z) → ℝ}

def Realized (F : Frame κ) (η : Wide) (c : ℝ)
    (μ : Measure Ω) (Q : Ω → I → Law Z) (g : (I → Z) → ℝ)
    (l : ℕ) (f : Fin n → Flow.Family) (y : ℝ) : Prop :=
  ∃ (J : Finset I) (z : I → Z) (L K : ℝ) (W : Precision.Forest.Layout Volume.Space Ω)
    (U : ∀ i, Branch (form (kinds (f i))) → Ω → ℝ),
    J.card ≤ l ∧
    Precision.Forest.Control F.protect F.ratio.val L F.cost K (markPrice F.ratio.val)
      (η.val*gapRate F.ratio.val) ∧
    Second μ W.leg ∧ Second μ W.gap ∧
    (∀ i, Precision.Forest.Tree W μ F.protect F.ratio.val L F.cost K (markPrice F.ratio.val)
      (η.val*gapRate F.ratio.val) (picture (f i)) (absolute (U i))) ∧
    Integrable (∏ i, Precision.Forest.reading F.protect F.ratio.val (picture (f i))
      (absolute (U i)) none) μ ∧
    (∀ i, Limited F.protect F.ratio.val c (f i) (U i)) ∧
    y = Precision.Forest.entry μ F.protect F.ratio.val univ f U Q J z g

def exponent (F : Frame κ) (η : Wide) (c : ℝ) := η.val / (η.val + rate F c)

theorem realized_bound {P : Fin n → Finset Site} {Y : Finset Site} {v s y : ℝ}
    (hq : Base μ Q q δ) (hf : ∀ v, g v ∈ Set.Icc 0 1)
    (ha : 0 < η.val) (hc : 0 < c) (hu : u ≤ 2)
    (A : Acceleration.Support.Layout F u v r s P Y)
    (w : ∀ i, Acceleration.Support.Fiber F u r (P i))
    (h : Realized F η c μ Q g l (A.family w) y) :
    |y| ≤ (2 * (q.mean g)^(exponent F η c) * (δ⁻¹)^l) * totalPrice F u r P η w := by
  obtain ⟨J,z,L,K,W,U,hj,hd,hl,hg,ht,hi,hx,rfl⟩ := h
  exact bound A w U hq hf J z hj ha hc hd hu hl hg ht hi hx

def Reports (T : Insertion.Reading F u r X) (η : Wide) (c : ℝ)
    (μ : Measure Ω) (Q : Ω → I → Law Z) (g : (I → Z) → ℝ) :=
  ∀ w, Realized F η c μ Q g (tag w).card (fun _ : Fin 1 => (chart w).val)
    (Slot.price F η.val (chart w).val * T η 0 w)

theorem reports_bound (hq : Base μ Q q δ) (hf : ∀ v, g v ∈ Set.Icc 0 1)
    (ha : 0 < η.val) (hc : 0 < c) (hu : u ≤ 2)
    (hs : Insertion.Scaled T η θ) (hr : Reports T η c μ Q g) :
    ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ w,
      |T a 0 w| ≤ 2 * (q.mean g)^(exponent F η c) * (δ⁻¹)^(tag w).card := by
  intro a h₁ h₂ w
  refine scaled hs h₁ h₂ w ?_
  have ht := hr w
  rw [← family_eq (chart w)] at ht
  simpa only [single_price] using
    realized_bound hq hf ha hc hu (identityLayout F u r X) (fun _ => chart w) ht

end Pairing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
