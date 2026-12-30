module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical.Expansion
import Mathlib.Tactic.Positivity

/-! The same recorded expansion responds to every admissible input.
The required input moment is chosen before the temporal tilt. -/

@[expose] public section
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
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
open Meet.Green (discount discount_pos)

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype I] {m : ℕ} {ν : ProbabilityMeasure Ω} {U : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {q : ℕ → Letters A} {Y : Measurement I ν U β q}
    {a n : ℕ}

def Charged (Y : Measurement I ν U β q) (a n : ℕ) (L : ℝ) : Prop :=
  ∀ i < n, Source.Charge ν (width (Y.ℓ (a+i))) L (Y.low (a+i)) (Y.coef (a+i))

structure Rate (Y : Measurement I ν U β q) (L : ℝ) (k l : ℕ) (d γ ρ D C : ℝ) : Prop where
  columns : ∀ {a n : ℕ} {e : Record I q a}, Genuine Y n e →
    ∀ j ≤ n, ∀ i < j, ∀ x : I, Source.Bound (chain q a j) k d (D*ρ^(j-i))
      (e.data.history.L i j (Pi.single x 1))
  drive : ∀ {a n : ℕ} {e : Record I q a}, Genuine Y n e → Charged Y a n L →
    ∀ {t o : ℕ} {z : ℕ → ∀ r, Word A r → ℝ} {d' τ : ℝ}, t ≤ n → 2*d ≤ d' → 0 < τ →
    (∀ i ≤ t, Admissible β (chain q a i) l d' (τ*discount γ (i-o)) (z i)) →
    Source.Drive (chain q a) (amount Y a n t z) (e.waves (limit t z)) t o k d γ (C*τ)

def Uniform (Y : Measurement I ν U β q) (L : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → ∃ d₀ > (0:ℝ), ∃ γ₀ > (0:ℝ), ∃ l : ℕ, 1 ≤ l ∧
    ∀ d, 0 < d → d ≤ d₀ → ∀ γ ∈ Set.Ioo (0:ℝ) γ₀, ∃ ρ ∈ Set.Ioo (0:ℝ) 1,
    ρ*Real.exp γ < 1 ∧ ∃ D > (0:ℝ), ∃ C > (0:ℝ), Rate Y L k l d γ ρ D C

theorem uniform (I : Type) [Fintype I] (hν : IsFreeBoundaryState betaChi ν)
    {H : ℝ} (hH : 0 < H) (hp : Pin H) :
    ∃ δ₀ > (0:ℝ), ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      [Nonempty A] {m : ℕ} {U : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
      {q : ℕ → Letters A} (Y : Measurement I ν U β q) {L : ℝ},
      1 ≤ m → 0 < L → Y.δ ≤ δ₀ → 2*((width m:ℝ)^3*H*Y.η) ≤ 1 → Uniform Y L := by
  obtain ⟨δ₁,hδ₁,h₁⟩ := Source.columns (I := I) hν hH hp
  obtain ⟨δ₂,hδ₂,h₂⟩ := Source.drive_after (E := I → ℝ) hν hH hp
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro A _ _ _ _ m U β q Y L hm hL hδ hη k hk
  obtain ⟨d₁,hd₁,D,hD,ρ,hρ,h₁⟩ := h₁ m Y.amplitude k hk Y.κ Y.positive
  obtain ⟨d₂,hd₂,γ₂,hγ₂,N,h₂⟩ := h₂ hm Y.amplitude hL k hk Y.κ Y.positive
  obtain ⟨γ₁,hγ₁,hfast⟩ := Source.threshold hρ
  have hl : 1 ≤ (N+1)*(2*(2*k)) := Nat.mul_pos (Nat.succ_pos N) (Nat.mul_pos two_pos
    (Nat.mul_pos two_pos hk))
  refine ⟨min d₁ d₂,lt_min hd₁ hd₂,min γ₁ γ₂,lt_min hγ₁ hγ₂,_,hl,fun d hd hdd γ hγ => ?_⟩
  obtain ⟨C,hC,h₂⟩ := h₂ d hd (hdd.trans (min_le_right _ _)) γ
    ⟨hγ.1,hγ.2.trans_le (min_le_right _ _)⟩
  refine ⟨ρ,hρ,hfast γ ⟨hγ.1,hγ.2.trans_le (min_le_left _ _)⟩,D,hD,C,hC,?_,?_⟩
  · intro a n e he j hj i hi x
    obtain ⟨_,_,g,_⟩ := he.active
    obtain ⟨_,_,_,Z,hx⟩ := he.recorded.expansion
    have hb := h₁ g (hδ.trans (min_le_left _ _)) hη (Λ := e.data.Λ) he.recorded.reads
      (fun i _ => Y.even (a+i)) Y.flat (M := e.data.history.M) (L := e.data.history.L)
      (b := e.data.history.b) (W := e.data.history.W) (Z := Z) he.recorded.kernel hx j hj i hi x
    exact hb.mono le_rfl (hdd.trans (min_le_left _ _)) le_rfl
  intro a n e he hc t o z d' τ ht hd' hτ hz
  obtain ⟨_,_,g,hg,hw⟩ := he.active
  rw [hw]
  have hb := h₂ g (hδ.trans (min_le_right _ _)) hη hg he.zero he.recorded.reads
    (fun i _ => Y.even (a+i)) Y.flat hc (z := limit t z) (o := o) hd' hτ
    (fun i _ => limit_admissible hl hτ.le hz i)
  exact ⟨fun j hj => hb.low j (hj.trans_le ht),fun j hj => hb.high j (hj.trans ht)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical
