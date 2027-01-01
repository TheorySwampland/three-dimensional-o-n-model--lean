module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Sum
import Mathlib.Tactic.Ring

/-! An observation can have separate representatives for the integral and size tests. In either case compare at the same nonzero real price and with the same initial vacuum. -/

@[expose] public section

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Physical.Stationary.Measured

open MeasureTheory Filter Network Network.Flow
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)
open UniqueCFT.Report (Law)
open Real (exp)
open Initial (Truncation Margin cap goal)
open Activation (Record)
open Activation.Record (Reading Test ceiling vacuum charge series)
open scoped Topology

variable {κ : Type} {F : Frame κ}
    {η θ : Wide} {B : ℝ} {δ r y t b C χ : ℝ}
    {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law Z}
    {q : Law (I → Z)} {n d a : ℕ} {g : (I → Z) → ℝ}
    {σ : Type} {M : Layout σ} {J : Finset σ} {c ε x z v : ℝ}

def Resolved (x z B r : ℝ) (n : ℕ) (v χ y : ℝ) (d : ℕ) :=
  Approaches (atTop : Filter ℕ) x z (cap B r n * v^χ) y r d n ∨
    y*|x-z| ≤ 9*(cap B r n*v^χ)*exp ((initialRate (y*r) d + r*y)*n)

theorem Resolved.bound (h : Resolved x z B r n v χ y d)
    (hr : Margin d C B (goal c ε) y r) (hi : Cut.Request M a c ε J δ)
    (hn : (n:ℝ)+1 ≤ C*J.card) (hv : 0 ≤ v)
    (he : |z-v| ≤ Initial.variation B r n * v^χ) :
    |x-v| ≤ δ/8 * v^χ := by
  rcases h with h|h
  · exact compare hr hi hn hv he h
  rw [mul_comm r y] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Initial.capacity hr hi hn)
    (Real.rpow_nonneg hv _))
  rw [add_mul,div_mul_eq_mul_div]
  refine (abs_sub_le x z v).trans (add_le_add ?_ he)
  rw [le_div_iff₀ (zero_lt_one.trans_le hr.positive),mul_comm _ y]
  exact h.trans_eq (by ring)

def Evaluated (μ : Measure Ω) (Q : Ω → I → Law Z)
    (g : (I → Z) → ℝ) (x v b χ B r y : ℝ) (d n : ℕ) :=
  ∃ (κ W : Type) (_hW : MeasurableSpace W) (F : Frame κ)
    (η θ : Wide) (A c t : ℝ) (X : Finset Site)
    (D : Record F W η θ A X) (T : Reading W) (w : W),
    χ = Pairing.exponent F η c ∧ B = ceiling θ ∧
    (D.Decoupled T c μ Q g ∨ D.Test T c μ Q g) ∧ D.used w = 0 ∧ D.graph w = empty ∧ X.card ≤ n ∧
    2*charge A b η θ*|t| ≤ r ∧
    Resolved x (series T θ (vacuum θ w) t) B r n v χ y d

theorem Evaluated.result (h : Evaluated μ Q g x (q.mean g) b χ B r y d n)
    (hr : Margin d C B (goal c ε) y r) (hi : Cut.Request M a c ε J δ)
    (hn : (n:ℝ)+1 ≤ C*J.card) (hc : exp r ≤ 3/2)
    (hq : Base μ Q q b) (hg : ∀ i, g i ∈ Set.Icc 0 1) :
    |x - q.mean g| ≤ δ/8 * (q.mean g)^χ := by
  obtain ⟨κ,W,hW,F,η,θ,A,C₁,t,X,D,T,w,rfl,rfl,ht,hw,he,hx,hp,hu⟩ := h
  rcases ht with ht|ht
  · exact hu.bound hr hi hn (q.mean_nonneg fun i => (hg i).1) (ht.change hq hg hx hc hp hw he)
  have hv := q.mean_nonneg fun i => (hg i).1
  refine hu.bound hr hi hn hv ?_
  exact (ht.change hq hg hw he hx ((Real.exp_le_exp.mpr hp).trans hc)
    (ht.hasSum hq hg _ (Activation.Record.vacuum_mem hw) hc hp)).trans
      (mul_le_mul_of_nonneg_right (Activation.Record.error_le
        (Activation.Record.charge_nonneg D hq.positive) hp) (Real.rpow_nonneg hv _))

end Physical.Stationary.Measured

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
