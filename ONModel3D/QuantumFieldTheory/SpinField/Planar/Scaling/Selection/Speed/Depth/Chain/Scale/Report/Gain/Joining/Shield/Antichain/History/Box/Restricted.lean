module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Limit

/-! A single spare exponent pays both for the locations retained by the experiment and for the number of cells of each linearly growing observation box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Finset Filter Reference Carrier MeasureTheory
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Reflect.Readout (expect)
open Translation (Tilt Positive Approximates Tilted)
open scoped Classical Topology

variable {B U : Type} [Fintype B] {m N : ℕ}
    [Fintype U] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U} {t : Balance.Track B ρ J b G}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {T : ℕ → Tilt (Word B m)} {s : ℝ} {K : ℕ → Word B m → Law B}

open Shield.Frontier.Letter (Register)
open Meet.Taylor (table)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {X : Type} {L M : ℕ} {η C F : ℝ} {q : Letters B} {hq : Trace.Strict q}

def Restricted (X : Type) (T : ℕ → Tilt (Word B m)) (s : ℝ) (J : Word B m → Law U)
    (b : U → B) (K : ℕ → Word B m → Law B) (hq : Trace.Strict q)
    (L M : ℕ) (η C F : ℝ) : Prop :=
  ∀ i : ℕ, ∀ S : Finset Site, S ⊆ box ((1+i)^2) → S.Nonempty →
    (S.card:ℝ)*(((width m:ℝ)^M)⁻¹)^i ≤ η →
    ∀ g : (↥S → B) → ℝ, (∀ z, |g z| ≤ 1) →
      ∃ N : ℕ, ∃ hN : S ⊆ box N, ∃ x z : ℕ → ℝ,
        Tendsto z atTop (𝓝 ((table q hq S).mean g)) ∧
        Tendsto (fun n => chart (T n) s J b K i (inside hN g) - x n) atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ∃ d : ℕ, ∃ R : Register X, (∑ j ∈ range d, (R.stops j).card) ≤ S.card ∧
          Layer F L d (schedule (C * ((width m:ℝ)^(i/2))⁻¹) ((((width m:ℝ)^M)⁻¹)^i)) 0 R (x n) (z n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
