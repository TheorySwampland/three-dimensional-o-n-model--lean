module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Allocation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Keep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Relay.Moment

/-! Recover the actual marked inputs at full precision and compare
their signed thick readings in any fixed moment. The finite test
chosen for the relay reuses the very same two readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Filter Finset Real PowerSeries WordJet TreeJet Critical
open Exchange.Cost (Rate)
open Wedge (tolerance)
open scoped Classical Topology

variable {k j r : ℕ} {p : Rate k}

def Moment (p : Rate k) (j r : ℕ) : Prop :=
  ∀ {Ω I : Type} [Fintype Ω] [Fintype I] (Q : Model Ω) (T : Kernel Ω I) (f g : I → Direction),
    (∀ o, testNorm k (p.s j) (f o) ≤ 6*p.B j) →
    (∀ o, testNorm k (p.s j) (g o) ≤ 6*p.B j) →
    Q.fare T k (p.s j) (f-g) ≤ (Exchange.Relay.fee k (p.B j)+1)*p.E j →
    (∑ i, Q.charge T i * testNorm k 1 ((f-g) i)^(r+1)) ≤ exp (-(p.decay/2)*j)

theorem moment (p : Rate k) (r : ℕ) (h : 8*((r:ℝ)+1)*p.low ≤ p.decay) :
    ∀ᶠ j : ℕ in atTop, Moment p j r :=
  Exchange.Relay.moment p r h

variable {A I W : Type} [Fintype A] [Fintype I] [Fintype W] {S : Finset Site} {U : Set Site}
    {m N : ℕ} {ρ : Spacing} {a : Signal.Mark}
    {Q : Model (↥S → A)}
    {T : Kernel (↥S → A) (Entry.Output A (TreeJet.Layout.sensor m N ρ j a))}
    {V : Kernel (↥S → A) I} {P : Kernel (↥S → A) W}
    {D H ε χ : ℝ} {C₀ : Prop} {u : I → Direction} {v : W → Direction}
    {f₁ f₀ : Layout.Readout A Direction m N j ρ}
    {g₁ g₀ : Layout.Readout A ℝ m N j ρ}

local notation "δ" => tolerance k
local notation "M" => exp ((p.cap+2)*j)
local notation "η" => exp (-H*j)
local notation "F₁" => select k (Arm.test ε k j) χ g₁ f₁ a
local notation "F₀" => select k (Arm.test ε k j) χ g₀ f₀ a

set_option maxHeartbeats 1300000 in
theorem evidence (h : Budget p j D H ε χ) (hm : Moment p j r)
    (hz : Allocation C₀ h.late.bounds Q T V P u v)
    (hv : Tested Q T V U k (p.s j) δ (p.τ j))
    (hp : Tested Q T P U k (p.s j) δ (p.τ j))
    (hf : f₁ a = reading Q T V k (p.s j) δ (p.B j) u)
    (hf' : f₀ a = reading Q T P k (p.s j) δ (p.B j) v)
    (hg : g₁ a = Q.average T V (fun i => coeff 0 (u i)))
    (hg' : g₀ a = Q.average T P (fun i => coeff 0 (v i)))
    (hD : ∀ o, |g₁ a o| ≤ D) (hD' : ∀ o, |g₀ a o| ≤ D) :
    Leg Q T V U k 1 M η u F₁ ∧ Leg Q T P U k 1 M η v F₀ ∧
    (C₀ → (∑ o, Q.charge T o * testNorm k 1 ((F₁) o-(F₀) o)^(r+1)) ≤ exp (-(p.decay/2)*j)) := by
  rw [hg] at hD
  rw [hg'] at hD'
  have hu : ∀ o, coeff 0 (f₁ a o) = g₁ a o := by rw [hf,hg]; exact fun _ => reading_zero ..
  have hu' : ∀ o, coeff 0 (f₀ a o) = g₀ a o := by rw [hf',hg']; exact fun _ => reading_zero ..
  have h₁ := h.direct_bound («δ» := δ) (u := u) hD
  have h₀ := h.direct_bound («δ» := δ) (u := v) hD'
  rw [h.keep hu (by rw [hf]; exact h₁),h.keep hu' (by rw [hf']; exact h₀),hf,hf']
  have hd := (Wedge.tolerance_pos k).le
  have ht := Exchange.Cost.half k
  exact ⟨h.direct_leg hv.passage hd ht hz.left hD hz.removed,
    h.direct_leg hp.passage hd ht hz.right hD' hz.removed',
    fun he => hm Q T _ _ h₁ h₀ (hz.fare he)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
end
