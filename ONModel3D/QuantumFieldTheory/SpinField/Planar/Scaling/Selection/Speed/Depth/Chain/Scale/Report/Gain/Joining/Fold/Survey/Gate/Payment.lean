module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Together
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Volume
import Mathlib.Tactic.Linarith

/-! A uniform bound for a trial price pays both one-sample alarm subproducts and the predictions from the shorter record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate

open Finset Filter MeasureTheory ProbabilityTheory StatisticalMechanics
open Frontier (Bounded reading moment)
open Precision.Portion (Moment)
open Growth.Private (Volume)
open Reference Reflect.Readout
open scoped Classical Topology

variable {A U I : Type} [Fintype A] [Fintype U] {m : ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {v : Volume ν A U m} {n i : ℕ} {R : I → Set (QFTInfra.Foundation.Point 2)}
    {κ δ r : ℝ}

abbrev Sample (v : Volume ν A U m) := Pattern 2 v.region × v.State

def probe (v : Volume ν A U m) (i : ℕ) (f : (Site → A) → ℝ) (x : Sample v) :=
  f (v.observe i x.2)

structure Payment (v : Volume ν A U m) (κ δ : ℝ) (P : I → Sample v → ℝ) where
  prior : I → Evidence v.State
  short : I → Evidence v.State
  alarm : I → Sample v → ℝ
  level : I → ℕ
  route : ∀ i, Route v.weight (prior i) (short i) (P i) (alarm i) δ
  floor : ∀ i, Floor v.weight (short i) κ
  order : ∀ i j, i ≠ j → level j ≤ level i →
    Recorded (prior i) (P j) ∧ Recorded (prior i) (alarm j) ∧ (short j).Adds (prior i)
  raw : Moment v.weight.law alarm δ
  reports : Moment v.weight.law (fun i => predicted v.weight (short i) (alarm i)) δ

variable {P : I → Sample v → ℝ}

theorem Payment.bound (h : Payment v κ δ P) (hk : 0 < κ) (hd : 0 < δ)
    (hr : 0 < r) (hu : r ≤ 1) (he : 3*δ ≤ r^4)
    (hp : ∀ i, (∫ x, P i x ∂v.weight.law) ≤ κ * δ) (S : Finset I) :
    moment v.weight.law P S ≤ (2*r)^S.card := by
  have h₁ : δ ≤ r^2 := (show δ ≤ 3*δ from by linarith).trans
    (he.trans (pow_le_pow_of_le_one hr.le hu (by decide : 2 ≤ 4)))
  have h₂ := h₁.trans (pow_le_one₀ hr.le hu)
  have hh := together h.route hk hd h₂ h.floor hp h.order hr hr hd.le
    (show 2*δ + δ ≤ r^4 from by linarith) (h.raw.mono hd.le h₁) h.reports S
  simpa only [Frontier.moment,Frontier.reading,Precision.Forest.value,Finset.prod_apply,two_mul] using hh

def Agrees (v u : Volume ν A U m) (i : ℕ) (S : Finset Site) : Prop :=
  ∀ f : (Site → A) → ℝ, Reads S f → (∫ x, probe v i f x ∂v.weight.law) =
    ∫ x, probe u i f x ∂u.weight.law

def Paid [Fintype I] (v : Volume ν A U m) (i n : ℕ) (R : I → Set (QFTInfra.Foundation.Point 2))
    (κ δ : ℝ) : Prop :=
  ∀ (T : I → Finset Site) (f : I → (Site → A) → ℝ),
    (∀ j, (T j : Set Site) ⊆ Division.center n ⁻¹' R j) →
    (∀ j, Reads (T j) (f j)) →
      ∃ u : Volume ν A U m, Agrees v u i (univ.biUnion T) ∧
        Nonempty (Payment u κ δ (fun j => probe u i (f j)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate
end
