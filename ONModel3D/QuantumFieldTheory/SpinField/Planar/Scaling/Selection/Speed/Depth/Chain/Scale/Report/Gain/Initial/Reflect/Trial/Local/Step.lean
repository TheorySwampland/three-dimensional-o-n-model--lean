module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Local.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The local-to-global density ratio and the one-cell logarithmic
score. Both read the current cell and ignore later spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open LayerBridge.Exterior (read)
open scoped ProbabilityTheory
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L R t : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {T : Finset Site} {i : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

/-- The true joint probability of a word and the spins. -/
abbrev samples (ν : ProbabilityMeasure Ω) (p : Reference.Letters A) (P : Sensor A 0 L) (R : ℕ) :=
  words p R ⊗ₘ P.posterior ν R

/-- One factor of the change of law. -/
def stepRatio (P : Sensor A 0 L) (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (t : ℕ) (T : Finset Site) (i : Site) (y z : Word A R) (σ : Ω) : ℝ :=
  localDensity P μ t T i y σ / density P (Carrier.extend z) T i σ

/-- The local log score used in the comparison. -/
def stepScore (P : Sensor A 0 L) (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (t : ℕ) (T : Finset Site) (i : Site) (y : Word A R) (σ : Ω) : ℝ :=
  siteLog P (Carrier.extend y) T i σ - Real.log (localDensity P μ t T i y σ)

theorem localDensity_congr {y z : Word A R} {σ τ : Ω} (P : Sensor A 0 L) (μ : Measure (Word A R × Ω))
    [IsProbabilityMeasure μ] (hkey : key L t T i (y,σ) = key L t T i (z,τ))
    (hi : ∀ w, index 0 L w = i → σ w = τ w) :
    localDensity P μ t T i y σ = localDensity P μ t T i z τ := by
  have he : read (tile 0 L i) σ = read (tile 0 L i) τ :=
    funext fun w => hi w.val (Block.mem_tile.mp w.property)
  rw [localDensity,localDensity,he,completion_congr μ hkey]

theorem stepRatio_congr (P : Sensor A 0 L) (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (t : ℕ) (y z : Word A R) {σ τ : Ω} (hs : ∀ w, index 0 L w ∉ T.erase i → σ w = τ w) :
    stepRatio P μ t T i y z σ = stepRatio P μ t T i y z τ := by
  have hk : key L t T i (y,σ) = key L t T i (y,τ) :=
    key_eq (fun _ _ => rfl) fun w hw => hs w fun h => (mem_sdiff.mp hw).2 (mem_erase.mp h).2
  rw [stepRatio,stepRatio,density_congr _ _ hs,localDensity_congr P μ hk fun w hw =>
    hs w fun h => (mem_erase.mp h).1 hw]

theorem stepRatio_bounds (h : Reported ν p P κ δ) (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (t : ℕ) (T : Finset Site) (i : Site) :
    ∃ B, ∀ y z, Test (stepRatio P μ t T i y z) B ∧ ∀ σ, 0 < stepRatio P μ t T i y z σ := by
  obtain ⟨a,ha,b,hg⟩ := density_bounds h.positive h.floor h.one T i
  obtain ⟨c,hc,d,hd⟩ := localDensity_bounds μ t h.positive h.floor h.one T i
  refine ⟨d/a,fun y z => ⟨⟨(hd y).1.1.div (hg (Carrier.extend z)).1.1,fun σ => ?_⟩,fun σ =>
    div_pos (hc.trans_le ((hd y).2 σ)) (density_pos ..)⟩⟩
  rw [stepRatio,abs_div,abs_of_pos (density_pos ..)]
  exact div_le_div₀ ((abs_nonneg _).trans ((hd y).1.2 σ)) ((hd y).1.2 σ) ha ((hg (Carrier.extend z)).2 σ)

theorem stepScore_eq (h : Reported ν p P κ δ) (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (t : ℕ) (T : Finset Site) (i : Site) (y z : Word A R) (σ : Ω) :
    stepScore P μ t T i y σ - increment P (Carrier.extend z) T i σ =
      Real.log ((P.read σ i).mass (Carrier.extend y i)) -
        Real.log ((P.read σ i).mass (Carrier.extend z i)) - Real.log (stepRatio P μ t T i y z σ) := by
  obtain ⟨a,ha,_,hd⟩ := localDensity_bounds μ t h.positive h.floor h.one T i
  rw [stepScore,stepRatio,Real.log_div (ha.trans_le ((hd y).2 σ)).ne' (density_pos ..).ne',
    density,Real.log_exp,siteLog,siteLog]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
