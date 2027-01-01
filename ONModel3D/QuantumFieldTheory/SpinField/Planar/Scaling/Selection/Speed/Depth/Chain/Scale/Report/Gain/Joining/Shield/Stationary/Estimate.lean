module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Budget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare a signed stopped history to the true free reading. The
empty history may itself be signed. Only its base point is required
to be a probability law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Physical.Stationary

open MeasureTheory Filter Network Network.Flow
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)
open UniqueCFT.Report (Law)
open Real (exp)
open Initial (Truncation Margin cap variation goal)
open Activation (Record)
open Activation.Record (Reading Test ceiling vacuum charge)
open scoped Topology

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site}
    {D : Record F W η θ B X} {T : Reading W} {δ r y t b C χ : ℝ}
    {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law Z}
    {q : Law (I → Z)} {n d a : ℕ} {g : (I → Z) → ℝ}
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {σ : Type} {M : Layout σ} {J : Finset σ} {c ε x z v : ℝ}

def Approaches (l : Filter ι) (x z H y r : ℝ) (d n : ℕ) :=
  ∃ f h : ι → ℝ, Tendsto f l (𝓝 x) ∧ Tendsto h l (𝓝 z) ∧
    ∀ᶠ i in l, ∃ (Y : Type) (S : Truncation Y H r d n (f i) (h i)), S.cost y ≤ y*r

theorem compare (hr : Margin d C B (goal c ε) y r)
    (hi : Cut.Request M a c ε J δ) (hn : (n:ℝ)+1 ≤ C*J.card)
    (hv : 0 ≤ v) (he : |z-v| ≤ Initial.variation B r n * v^χ)
    (hu : Approaches l x z (cap B r n * v^χ) y r d n) :
    |x-v| ≤ δ/8 * v^χ := by
  obtain ⟨f,h,hf,hh,hu⟩ := hu
  have hp := Real.rpow_nonneg hv χ
  have hb : 0 ≤ cap B r n * v^χ :=
    mul_nonneg (mul_nonneg hr.bound (Real.exp_pos _).le) hp
  have hm : y * |x-z| ≤ 9 * (cap B r n * v^χ) * exp ((initialRate (y*r) d + y*r)*n) := by
    refine le_of_tendsto ((hf.sub hh).abs.const_mul y) ?_
    filter_upwards [hu] with i hi
    obtain ⟨Y,S,hs⟩ := hi
    exact (S.error hr.positive hr.radius hr.initial hr.exponential hb (hs.trans hr.later)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (add_le_add le_rfl hs) (Nat.cast_nonneg n))) (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Initial.capacity hr hi hn) hp)
  rw [add_mul,div_mul_eq_mul_div]
  refine (abs_sub_le x z v).trans (add_le_add ?_ he)
  rw [le_div_iff₀ (zero_lt_one.trans_le hr.positive),mul_comm _ y]
  exact hm.trans_eq (by ring)

theorem estimate (hr : Margin d C (ceiling θ) (goal c ε) y r)
    (hi : Cut.Request M a c ε J δ) (hn : (n:ℝ)+1 ≤ C*J.card)
    (hq : Base μ Q q b) (hg : ∀ i, g i ∈ Set.Icc 0 1) (ht : D.Test T χ μ Q g)
    {w : W} (hw : D.used w = 0) (he : D.graph w = empty)
    (hx : X.card ≤ n) (hc : exp r ≤ 3/2) (hp : 2*charge B b η θ*|t| ≤ r)
    (hs : HasSum (fun k => N.eval W (vacuum θ w) (T θ k) * t^k) z)
    (hu : Approaches l x z (cap (ceiling θ) r n * (q.mean g)^(Pairing.exponent F η χ)) y r d n) :
    |x-q.mean g| ≤ δ/8 * (q.mean g)^(Pairing.exponent F η χ) := by
  have hv := q.mean_nonneg fun i => (hg i).1
  refine compare hr hi hn hv ?_ hu
  exact (ht.change hq hg hw he hx ((Real.exp_le_exp.mpr hp).trans hc) hs).trans
    (mul_le_mul_of_nonneg_right (Activation.Record.error_le
      (Activation.Record.charge_nonneg D hq.positive) hp) (Real.rpow_nonneg hv _))

end Physical.Stationary

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
