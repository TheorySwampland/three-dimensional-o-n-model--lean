module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source.Column
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Initial
import Mathlib.Tactic.Positivity

/-! A record of the actual low columns together with the response
to every potential input. Its columns are chosen once, at zero input. -/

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
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype I] {m : ℕ} {ν : ProbabilityMeasure Ω} {U : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {q : ℕ → Letters A} {Y : Measurement I ν U β q}
    {a n : ℕ}

structure Record (I : Type) (q : ℕ → Letters A) (a : ℕ) where
  data : Entry I q a
  waves : (ℕ → ∀ r, Word A r → ℝ) → ∀ _ j : ℕ, Hilbert (chain q a j)

instance : Inhabited (Record I q a) where
  default := ⟨default,fun _ _ _ => 0⟩

structure Genuine (Y : Measurement I ν U β q) (n : ℕ) (e : Record I q a) : Prop where
  recorded : Recorded Y n e.data
  zero : e.data.Λ 0 = 0
  active : ∃ s : ℕ, ∃ 𝒱 : ℕ → Set (Ω → A → ℝ),
    ∃ h : Stage ν m s n U Y.law β (fun i => Y.ℓ (a+i)) (fun i => Y.P (a+i))
      (fun i => q (a+i)) Y.κ Y.δ Y.C Y.η (fun i => Y.low (a+i)) (fun i => Y.coef (a+i)) 𝒱,
    (∀ i t : ℕ, i+t < n+1 → ∀ j ≥ 4, Tree.Visits ν (q (a+i)).toMeasure id
      (Tree.power (Meet.Terminal.rule h.interior) t) j Y.δ) ∧
      e.waves = Source.waves h e.data.Λ

theorem record (I : Type) [Fintype I] (hν : IsFreeBoundaryState betaChi ν)
    {H : ℝ} (hH : 0 < H) (hp : Pin H) :
    ∃ δ₀ > (0:ℝ), ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      [Nonempty A] {m : ℕ} {U : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
      {q : ℕ → Letters A} (Y : Measurement I ν U β q),
      1 ≤ m → Y.δ ≤ δ₀ → 2*((width m:ℝ)^3*H*Y.η) ≤ 1 →
      ∃ d > (0:ℝ), ∃ D > (0:ℝ), ∃ ρ ∈ Set.Ioo (0:ℝ) 1,
      ∀ {a n : ℕ}, Active Y a n → ∃ e : Record I q a, Genuine Y n e ∧
        ∀ h : ∀ j S z, 0 < entries (chain q a j) S z, e.data.history.Estimates h 2 n d D ρ 1 := by
  obtain ⟨δ₀,hδ₀,hst⟩ := Stage.expansion_after (I := I) hν hH hp
  refine ⟨δ₀,hδ₀,?_⟩
  intro A _ _ _ _ m U β q Y hm hδ hη
  obtain ⟨d,hd,ρ,hρ,ρ₀,hρ₀,h⟩ := hst hm Y.amplitude 2 two_pos Y.κ Y.positive
  obtain ⟨D,hD,h⟩ := h d hd le_rfl
  obtain ⟨S,_,h⟩ := h 0
  refine ⟨d,hd,D,hD,ρ,hρ,?_⟩
  intro a n ha
  obtain ⟨s,𝒱,g,hg⟩ := ha
  obtain ⟨Λ,hΛ₀,hΛ⟩ := g.exists_low (fun i => Y.add (a+i)) (fun i => Y.smul (a+i))
  have hz (i : ℕ) (_ : i ≤ n) :
      Admissible β (chain q a i) ((0+1)*(2*(2*2))) (2*d) 0 0 :=
    ⟨Tier.zero_decays (by decide),fun _ _ _ => rfl,fun r => by simp [Spin.wordMean]⟩
  have hpos := hρ₀.1
  obtain ⟨M,L,b,W,w,hM,hx,hL,hw,hm',hb⟩ :=
    h g hδ hη hg (Λ := Λ) hΛ₀ hΛ (fun i _ => Y.even (a+i)) Y.flat
      (z := fun _ => 0) (τ := fun _ => 0) (e := Spin.Sweep.entry 1) le_rfl
      (fun i _ => Spin.Sweep.entry_pos one_pos i) hz
      (fun i _ => by
        rw [zero_mul,mul_zero,mul_zero]
        exact mul_nonneg (Spin.Sweep.entry_pos one_pos _).le (pow_nonneg hpos.le _))
  let e : Record I q a := ⟨⟨Λ,⟨M,L,b,W,w⟩⟩,Source.waves g Λ⟩
  have hs : ∀ j < n, U.push (chain q a j) = chain q a (j+1) :=
    fun j hj => g.push (j+1) (by omega)
  have he : Recorded Y n e.data := ⟨hΛ,hM,fun i => g.homogeneous (i+1),
    fun i => (g.reported (i+1)).entries_pos,hs,fun i => summed (chain q a i) 0,hx⟩
  exact ⟨e,⟨he,hΛ₀,s,𝒱,g,hg,rfl⟩,fun _ => ⟨hL,hw,hm',hb⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical
end
