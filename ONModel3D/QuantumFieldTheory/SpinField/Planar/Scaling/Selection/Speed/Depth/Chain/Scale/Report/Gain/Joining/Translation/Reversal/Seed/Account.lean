module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Decoupled

/-! Each occupancy class has an actual summable continuation. A local cost permits the bound to hold on the entire domain without counting unused positions. -/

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

open Real (exp)
open UniqueCFT.Report (Law)

variable {Ω I U : Type} [MeasurableSpace Ω] [Fintype I] [Fintype U] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law U}
    {q : Law (I → U)} {δ C M c₀ B₀ t : ℝ} {g : (I → U) → ℝ}
    {E : Record F W a η B₀ X}
    (x : ℕ → N W) (sites : W → Finset Site) (hs : Measurable sites) (T : Reading W)

structure Account (t : ℝ) : Prop where
  confined : ∀ w, sites w ⊆ X
  natural : D.closed
  scaled : D.Scaled T
  velocity : D.Velocity T
  summed : ∀ Y ∈ X.powerset, HasSum (fun i => (collected T η (D.activation x sites hs Y) t i : ℂ))
    ((t:ℂ)^Y.card * D.readPanel x sites hs T t Y)

theorem account (hv : ∀ w, sites w ⊆ X) (hd : D.closed)
    (hT : D.Scaled T) (hp : D.Velocity T)
    (h : E.Decoupled T c₀ μ Q g) (hq : Base μ Q q δ) (hg : ∀ i, g i ∈ Set.Icc 0 1)
    (he : E.used = D.used)
    (hu : ∀ l, x l ∈ grade D.used (n+l))
    (ho : ∀ i, (D.operation i).Local (grade (fun w => (sites w).card)))
    (hz : ∀ l, x l ∈ grade (fun w => (sites w).card) l)
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hx : ∀ Y ⊆ X, ∀ i, ‖D.activation x sites hs Y i‖ ≤ M*C^i)
    (hc : exp (2*charge B₀ δ a η*|t|) ≤ 3/2)
    (hδ : δ⁻¹*C*|t| ≤ 1/2) : D.Account x sites hs T t := by
  refine ⟨hv,hd,hT,hp,fun Y hy => ?_⟩
  exact h.restore hq hg le_rfl hc
    (fun j => by rw [he]; exact D.activated_grade x sites hs hu Y j)
    hC hM (hx Y (mem_powerset.mp hy)) hδ
    (fun j hj => D.activated_order x sites hs (ho j) hz hj)

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
