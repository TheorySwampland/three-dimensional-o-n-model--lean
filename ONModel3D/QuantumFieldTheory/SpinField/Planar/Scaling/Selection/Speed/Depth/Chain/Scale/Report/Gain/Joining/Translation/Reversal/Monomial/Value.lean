module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Signed

/-! A stamped graph has both bounds required by the physical generator. When the graph and the register are empty its value is the original pin probability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial

open Finset MeasureTheory Reference Critical Network Network.Flow
open UniqueCFT.Report (Law splice)
open Shield.Frontier.Letter (Base)
open Shield.Frontier.Letter.Activation (Label)
open Shield.Frontier.Letter.Pairing (Two complexity)
open Shield.Zoom (signedMass bareCost bare_low bare_high)
open Acceleration.Support (Fiber)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)
open scoped Classical
variable {A : Type} [Fintype A] {M : Finset Site}
    {P : Reference.Sensor (Field 2) A} {μ : FieldLaw 2}
    {κ : Type} {F : Frame κ} {η θ : Wide} {u r c : ℝ} {X : Finset Site}

variable {H : Responses F u r X M A}

theorem stamped_eq (p : ↥M → A) (w : Label.State (↥M) A F u r X) {v : Field 2 → ℝ}
    (h : ∀ x, H w.1.seen w.2 x = signedMass P μ (unassigned M w.1.seen) v x) :
    stamped p H w = ∫ ω, (Law.array (readings P M ω)).mean
      (fun y => indicator p (splice w.1.seen w.1.value y)) * v ω ∂μ.toMeasure := by
  unfold stamped
  by_cases hw : ∀ i ∈ w.1.seen, w.1.value i = p i
  · simp only [ite_eq_left hw,h,masked_indicator]
    rfl
  simp only [ite_eq_right hw,masked_indicator,zero_mul,integral_zero]

variable (h : SignedPins P μ c H)
include h

theorem SignedPins.two (hF : 1 ≤ F.cost) (η : Wide) (p : ↥M → A)
    (w : Label.State (↥M) A F u r X) :
    Two F η c μ.toMeasure (readings P M) (indicator p)
      w.1.seen.card w.2.val (stamped p H w) := by
  obtain ⟨v,_,hv,he⟩ := h.low w.1.seen w.2
  refine ⟨?_,w.1.seen,w.1.value,v,le_rfl,stamped_eq p w he,
    fun ω => (hv ω).trans (bare_low hF η c _)⟩
  unfold stamped
  split
  · exact (single_le_sum (f := fun x => |H w.1.seen w.2 x|)
      (fun _ _ => abs_nonneg _) (mem_univ _)).trans
        ((h.high _ _).trans (bare_high F η w.2.val))
  rw [abs_zero]
  exact mul_nonneg (Slot.price_pos ..).le (Real.exp_pos _).le

theorem SignedPins.initial (p : ↥M → A) (w : Label.State (↥M) A F u r X)
    (hw : w.1.seen.card = 0) (hm : w.2.val = empty) :
    stamped p H w = ∫ ω, (Law.array (readings P M ω)).mean (indicator p) ∂μ.toMeasure := by
  have he : ∀ x, H w.1.seen w.2 x =
      signedMass P μ (unassigned M w.1.seen) 1 x := by
    rw [card_eq_zero.mp hw]
    exact h.origin _ hm
  rw [stamped_eq p w he]
  have h₀ (y : ↥M → A) : splice w.1.seen w.1.value y = y := by
    funext i
    rw [splice,card_eq_zero.mp hw,ite_eq_right (notMem_empty _)]
  simp only [h₀,Pi.one_apply,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
