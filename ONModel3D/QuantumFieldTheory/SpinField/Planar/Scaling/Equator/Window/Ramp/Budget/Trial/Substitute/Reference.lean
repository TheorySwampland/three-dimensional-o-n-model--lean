module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Wire
import Mathlib.Tactic.Ring

/-! Pass from product Haar densities of the mixed experiment to the
unconditional true-window reference of the wired comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory StatisticalMechanics Finset
open NonGaussian (betaChi)
open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {X : ℝ}

variable {μ : Channel.State} {Q T : Finset Site} {β : ℝ}

/-- Convert a channel on the independent sphere reference to the
unconditional marginal of the auxiliary state. -/
def relative {Y : Type} (β : ℝ) (μ : Channel.State) (Q : Finset Site)
    (k : Y → Pattern 2 Q → ℝ) (y : Y) (x : Pattern 2 Q) :=
  k y x / windowDensity 2 Q (β,μ) x

theorem integral_relative (hμ : ResamplesWindow β Q μ) (f : Pattern 2 Q → ℝ) :
    (∫ x, f x / windowDensity 2 Q (β,μ) x ∂Relay.base μ Q) =
      ∫ x, f x ∂reference 2 Q := by
  have he : Relay.base μ Q =
      (reference 2 Q).withDensity (fun x => ENNReal.ofReal (windowDensity 2 Q (β,μ) x)) :=
    marginal_eq_withDensity hμ
  rw [he,
    integral_withDensity_eq_integral_toReal_smul
      (windowDensity 2 Q (β,μ)).continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp only [ENNReal.toReal_ofReal (windowDensity_pos ..).le, smul_eq_mul,
      mul_div_cancel₀ _ (windowDensity_pos ..).ne'])

theorem variation (hμ : ResamplesWindow β Q μ) {Y : Type}
    (k : Y → Pattern 2 Q → ℝ) (y : Y) (σ : Channel.Field) :
    (∫ x, |relative β μ Q k y x - Relay.channel β μ T Q σ x| ∂Relay.base μ Q) =
      ∫ x, |k y x - windowDensity 2 Q (β, updateLaw β T σ) x| ∂reference 2 Q := by
  simp only [relative,Relay.channel,LayerBridge.Exterior.ratio,← sub_div,abs_div,
    abs_of_pos (windowDensity_pos ..)]
  exact integral_relative hμ _

variable {Y : Type} [TopologicalSpace Y] {k : Y → Pattern 2 Q → ℝ}

theorem continuous_relative (β : ℝ) (μ : Channel.State) (hk : Continuous k.uncurry) :
    Continuous (relative β μ Q k).uncurry :=
  hk.div ((windowDensity 2 Q (β,μ)).continuous.comp continuous_snd)
    fun _ => (windowDensity_pos ..).ne'

omit [TopologicalSpace Y] in
theorem relative_pos (β : ℝ) (μ : Channel.State) (hk : ∀ y x, 0 < k y x) (y : Y) (x : Pattern 2 Q) :
    0 < relative β μ Q k y x := div_pos (hk y x) (windowDensity_pos ..)

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {ρ : Measure Y} [IsFiniteMeasure ρ]

/-- The two priors and the two-sign experiment need no change of reference. -/
theorem prior_relative (hμ : ResamplesWindow β Q μ)
    (hk : Continuous k.uncurry) (hk' : ∀ y x, 0 < k y x) (p q : Prior ρ) :
    divergence (Relay.base μ Q) (p.out (relative β μ Q k)) (q.out (relative β μ Q k)) =
      divergence (reference 2 Q) (p.out k) (q.out k) := by
  let d := windowDensity 2 Q (β,μ)
  have he (x : Pattern 2 Q) (u : Prior ρ) :
      u.out (relative β μ Q k) x = u.out k x / d x := by
    simp only [Prior.out,relative,← mul_div_assoc,integral_div,d]
  rw [divergence, divergence, ← integral_relative hμ (fun x => delta (p.out k x) (q.out k x))]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  dsimp only
  rw [he, he, delta, delta, Real.log_div (p.out_pos hk hk' x).ne' (windowDensity_pos ..).ne',
    Real.log_div (q.out_pos hk hk' x).ne' (windowDensity_pos ..).ne']
  unfold d
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
