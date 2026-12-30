module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Compare

/-! State the exact right-chain expansion used by both comparisons.
Its two time decay rates are fixed before the clipping order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive

open Filter Finset MeasureTheory Reference
open Selection.Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Sweep (History Trends Resolved entry)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {N m : ℕ} {U : Channel (width m) A} {E : Detector A X} {v : Letters A}

def Produces (I : Type) [Fintype I] (β : Group3 →* Equiv.Perm A) (l : Filter ℕ)
    (q : ℕ → Letters A) (hfix : U.push v = v) (hh₀ : Homogeneous v)
    (h₀ : ∀ S x, 0 < entries v S x) (hN : E.sites ⊆ box N)
    (k N₀ : ℕ) (ρ ρ₀ d D d' b S C γ₀ : ℝ) : Prop :=
  ∀ {ι : Type} {F : Filter ι} [F.NeBot] {a K : ι → ℕ} {p : ι → ℕ → Letters A}
    (hp : ∀ s j V x, 0 < entries (p s j) V x) (hh : ∀ s j, Homogeneous (p s j))
    {V : ι → ℕ → ∀ r, Word A r → ℝ} {y B P : ι → ℝ} {D₀ T γ : ℝ},
    0 < γ → γ ≤ γ₀ → Tendsto K F atTop → Spans l F a K →
    (∀ s, p s = fun i => q (a s+(i+1))) →
    (∀ᶠ s in F, Inputs β U (p s) (V s) k N₀ (3*K s+1) d' b D₀ (B s) (y s)) →
    (∀ᶠ s in F, ∀ j ≤ 3*K s+1, Decays (p s j) (2*k) d T (V s j)) →
    (∀ᶠ s in F, 0 < y s ∧ 0 ≤ B s ∧ Clips m N₀ (3*K s+1) S D₀ ρ₀ (y s) ∧
      Pays m (3*K s+1) C (B s) (P s)) →
    ∃ (H : ∀ s, History I (p s)) (M₀ : ℕ → (I → ℝ) →L[ℝ] I → ℝ)
      (L₀ : ℕ → (I → ℝ) →ₗ[ℝ] Hilbert v),
      (∀ᶠ s in F, (H s).Estimates (hp s) k (3*K s+1) d D ρ (y s)) ∧
      (∀ᶠ s in F, (H s).Related (hh s) (V s) k (3*K s+1) d T (P s)) ∧
      Trends F K H M₀ L₀ ∧ Resolved hfix hh₀ h₀ hN M₀ L₀ γ

def Builds (I : Type) [Fintype I] (β : Group3 →* Equiv.Perm A) (l : Filter ℕ)
    (q : ℕ → Letters A) (hfix : U.push v = v) (hh₀ : Homogeneous v)
    (h₀ : ∀ S x, 0 < entries v S x) (hN : E.sites ⊆ box N) (γ₀ : ℝ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ ρ ∈ Set.Ioo (0:ℝ) 1, ∃ ρ₀ ∈ Set.Ioo (0:ℝ) 1,
    ∀ N₀ : ℕ, ∀ d' > (0:ℝ), ∀ b > (0:ℝ), ∀ d₀ > (0:ℝ),
    ∃ d > (0:ℝ), d ≤ d₀ ∧ ∃ D > (0:ℝ), ∃ S > (0:ℝ), ∃ C > (0:ℝ),
      Produces I β l q hfix hh₀ h₀ hN k N₀ ρ ρ₀ d D d' b S C γ₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive
