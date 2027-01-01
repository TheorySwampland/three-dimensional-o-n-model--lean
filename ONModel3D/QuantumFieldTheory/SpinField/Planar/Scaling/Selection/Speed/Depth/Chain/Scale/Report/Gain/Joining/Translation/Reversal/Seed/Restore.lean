module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Majorant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Unmarked

/-! Read the forward continuation at a width shared with the end of the reverse expansion. Both the number of used letters and the number of occupied sites can be tracked. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical Topology

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Acceleration.Start (Channel damp damp_bound width_lower width_upper width_zero price_damp)
open Slot (price price_pos)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ a b c : Wide} {B : ℝ} {X : Finset Site} {n k m j l : ℕ}
    (D : Record F W η θ B X)

open Precision.Shuffle (advance follows splitAt coefficient sign)
variable (x : ℕ → N W) (t : ℝ)

variable {T : Reading W} (sites : W → Finset Site)

open Real (exp)
open UniqueCFT.Report (Law)

variable {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law Z}
    {q : Law (I → Z)} {δ C c₀ B₀ : ℝ} {g : (I → Z) → ℝ}
    {E : Record F W a η B₀ X}

def readPanel (hs : Measurable sites) (T : Reading W) (z : ℂ) :=
  panel (W := fun _ => W) (fun _ => T) η (D.activation x sites hs) z

theorem recovered_sum (hs : Measurable sites)
    (h : E.Decoupled T c₀ μ Q g) (hq : Base μ Q q δ) (hg : ∀ i, g i ∈ Set.Icc 0 1)
    (he : E.used = D.used)
    (hu : ∀ l, x l ∈ grade D.used (n+l))
    (ho : ∀ i, (D.operation i).Local (grade (fun w => (sites w).card)))
    (hv : ∀ l, x l ∈ grade (fun w => (sites w).card) l)
    (hC : 1 ≤ C) (hx : ∀ i, ‖x i‖ ≤ C^(X.card+i))
    (hc : exp (2*charge B₀ δ a η*|t|) ≤ 3/2)
    (hd : δ⁻¹*D.majorant C*|t| ≤ 1/2) (Y : Finset Site) :
    HasSum (fun i => (collected T η (D.activation x sites hs Y) t i : ℂ))
      ((t:ℂ)^Y.card * D.readPanel x sites hs T t Y) := by
  have hp := zero_le_one.trans (D.majorant_one hC)
  exact h.restore hq hg le_rfl hc
    (fun j => by rw [he]; exact D.activated_grade x sites hs hu Y j)
    hp (pow_nonneg hp _) (D.active_bound x sites hs hC hx Y) hd
    (fun j hj => D.activated_order x sites hs (ho j) hv hj)

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
