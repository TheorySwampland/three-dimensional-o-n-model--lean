module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse.Answer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Solve the two equations with the chosen seed. Every parameter
of this construction is independent of the order of the input jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical

open Filter Finset MeasureTheory Reference
open Meet.Reading (Hilbert positive)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Spin (Stage Reads Admissible)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (Measurement Entry Recorded Active chain)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open NonGaussian (betaChi)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
open Chain.Scale.Report.Gain.Carrier.Spin.Run (Available Matched Moments)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (Trends padded)
open Chain.Scale.Report.Gain.Carrier.Recursion (Moving)
open Real (exp log)
open Critical
open Selection.Letter.Packet.Field (Model)
open Chain.Scale.Report.Gain.Carrier.Contact (model_positive)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (Identifies)
open Chain.Scale.Report.Gain.Carrier.Spin.Signal (stationaryKernel)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Spans)

universe u
open Meet.Green (discount discount_pos)
open Reverse (Cost Answer)

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype I] {m N L : ℕ} {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ : ℝ}
    {v : Model Q Δ m A} {q : ℕ → Letters A} {Y : Measurement I ν v.K v.U.letter q}
    {ι : Type} {l : Filter ℕ} {G : Filter ι} {a K S : ι → ℕ} {B ε η γ κ : ℝ}
    {M₀ : ℕ → (I → ℝ) →L[ℝ] I → ℝ} {U₀ : (I → ℝ) →ₗ[ℝ] Hilbert v.q}
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {hc : Meet.Mixing.Interior v.K} {hκ : 0 < κ} {hq : ∀ s j, Lower (chain q (a s) j) κ}
    {E : Detector A X} {hN : E.sites ⊆ box N} {hs : ∀ s, N ≤ S s}
variable (w : Seed Y B G K M₀ U₀ hc hκ hq E hN hs)

namespace Seed

def field (s : ι) (z : ℕ → ∀ r, Word A r → ℝ) (b : ℕ → Reverse.Row A (S s)) (x : X) :=
  Reverse.potential hc hκ (hq s) E hN (hs s) (w.record s).data.history.L (w.inverse.solve s) x
    (amount Y (a s) (3*K s+1) (2*K s) z) ((w.record s).waves (limit (2*K s) z)) b

def law (s : ι) (z : ℕ → ∀ r, Word A r → ℝ) (b : ℕ → Reverse.Row A (S s)) (x : X) :=
  Reverse.law hc hκ (hq s) (S s) (2*K s) (w.field s z b x) b

variable {k j t p : ℕ} {d d' ρ D C P Q₁ M ω F τ : ℝ}

def Solves (s : ι) (hh : ∀ i, Homogeneous (chain q (a s) i))
    (hstep : ∀ i < 2*K s, v.K.push (chain q (a s) i) = chain q (a s) (i+1))
    (k j p t : ℕ) (d γ A₁ A₂ A₃ : ℝ) : Prop :=
  ∀ {τ d' : ℝ} {z : ℕ → ∀ r, Word A r → ℝ} {b : ℕ → Reverse.Row A (S s)} {x : X},
    0 < τ → 2*d ≤ d' →
    (∀ i ≤ 2*K s, Admissible v.U.letter (chain q (a s) i) p d' (τ*discount γ (i-K s)) (z i)) →
    (∀ i < 2*K s, Cost (chain q (a s) i) j t (τ*discount γ (i-K s)) (b i)) →
    ‖x‖ ≤ τ →
    Answer hc hκ (hq s) E hN (hs s) hh hstep (fun i => summed (chain q (a s) i) (z i)) b x
      k (2*j) (t+1) d γ w.inverse.t (A₁*τ) (A₂*τ) (A₃*τ) (w.field s z b x) (w.law s z b x)

theorem solve (hh : ∀ s i, Homogeneous (chain q (a s) i))
    (hk : 2 ≤ k) (hd : 0 < d) (hγ : 0 ≤ γ) (hr : ρ ∈ Set.Ioo (0:ℝ) 1)
    (hρ : ρ*exp γ < 1) (hD : 0 < D) (hC : 0 < C)
    (hQ : 0 < Q₁) (hM : 0 ≤ M) (hω : γ < ω) (hF : 0 < F) (hP : 0 < P)
    (hrate : Rate Y B k p d γ ρ D C)
    (hctrl : ∀ᶠ s in G, Forward.Controls (w.record s).data.history.M (w.inverse.solve s)
      γ Q₁ w.inverse.t)
    (hdec : ∀ᶠ s in G, Forward.decay (q := chain q (a s)) (K s) (K s)
      (Forward.detector hc hκ (hq s) (hs s) E hN (K s)) k d ω M)
    (hrev : ∀ᶠ s in G, Reverse.Rate hc hκ (hq s) (S s) (2*K s) (K s) j t d γ F P)
    (hstep : ∀ᶠ s in G, ∀ i < 2*K s, v.K.push (chain q (a s) i) = chain q (a s) (i+1)) :
    ∃ A₁ > (0:ℝ), ∃ A₂ ≥ (0:ℝ), ∃ A₃ > (0:ℝ),
      ∀ᶠ s in G, ∃ hstep, w.Solves s (hh s) hstep k j p t d γ A₁ A₂ A₃ := by
  let L := C+1
  let T := L+F*L*(1+N)^(t+1)*Sensor.weight E hN
  let H := Q₁*((1+Forward.expense M ω γ)*T)
  let R := Source.gain (Fintype.card I*D) ρ γ*H+T
  have hL : 0 < L := by unfold L; positivity
  have hT : 0 < T := by unfold T; have := Sensor.weight_nonneg E hN; positivity
  have hH : 0 < H := by unfold H; have := Forward.expense_nonneg hM hω; positivity
  have hR : 0 < R := by
    exact add_pos_of_nonneg_of_pos (mul_nonneg (Source.gain_nonneg (by positivity) hρ) hH.le) hT
  refine ⟨R,hR,Fintype.card I*(D*ρ)*H,by have := hr.1; positivity,F*(P*R+L),by positivity,?_⟩
  filter_upwards [w.genuine,w.charged,w.calibrated,hctrl,hdec,hrev,hstep]
    with s he hc₁ hcal hctrl hdec hrev hstep
  refine ⟨hstep,?_⟩
  intro τ d' z b x hτ hd' hz hb hx
  have ht : 2*K s ≤ 3*K s+1 := by omega
  have h₁ := he.expansion ht (hh s) (fun i => positive (hq s i) hκ) hstep z
  have h₂ := hrate.drive he hc₁ ht hd' hτ hz
  have h₃ : C*τ ≤ L*τ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hτ.le
  have h₄ : τ ≤ L*τ := le_mul_of_one_le_left hτ.le (le_add_of_nonneg_left hC.le)
  have h₅ : Source.Drive (chain q (a s)) (amount Y (a s) (3*K s+1) (2*K s) z)
      ((w.record s).waves (limit (2*K s) z)) (2*K s) (K s) k d γ (L*τ) := by
    refine ⟨fun i hi => (h₂.low i hi).trans ?_,fun i hi => (h₂.high i hi).mono le_rfl le_rfl ?_⟩
    all_goals exact mul_le_mul_of_nonneg_right h₃ (discount_pos _ _).le
  have ha := Reverse.answer hc hκ (hq s) E hN (hs s) hk hd hγ hr.1.le hρ hD.le hQ.le hM hω
    hF.le hP.le hctrl hdec hcal h₁ (fun j hj => hrate.columns he j (hj.trans ht))
    hrev (mul_pos hL hτ) h₅ (G := b) (fun i hi => (hb i hi).mono
      (mul_nonneg hτ.le (discount_pos _ _).le) le_rfl le_rfl
      (mul_le_mul_of_nonneg_right h₄ (discount_pos _ _).le)) (hx.trans h₄)
  dsimp only at ha
  unfold law field R H T
  convert ha using 1 <;> ring

end Seed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical
end
