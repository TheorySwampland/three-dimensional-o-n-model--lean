module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Recover.Absolute
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! Finite continuous testing suffices for the full integrated
variation. No cardinality factor occurs when the bins are refined. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Recover

open MeasureTheory

variable {Z Y : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [MeasurableSpace Z]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y]
    [SecondCountableTopology Z] [SecondCountableTopology Y] [BorelSpace Z] [BorelSpace Y]
    {F : Z × Y → ℝ} {A : ℝ}

/-- The pointwise absolute integral can be recovered from tests selected
before the first variable is sampled. -/
theorem from_bins (π : Measure Z) [IsProbabilityMeasure π]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] (hF : Continuous F)
    (ht : ∀ {ι : Type} [Fintype ι] (φ : ι → C(Y, ℝ)), Bins φ →
      (∫ z, ∑ i, |∫ y, φ i y * F (z,y) ∂ρ| ∂π) ≤ A) :
    (∫ a, |F a| ∂π.prod ρ) ≤ A := by
  by_contra! h
  let ε := ((∫ a, |F a| ∂π.prod ρ) - A) / 4
  have hε : 0 < ε := div_pos (sub_pos.mpr h) (by norm_num)
  obtain ⟨I,φ,hφ,hu⟩ := fine hF hε
  have hc (i : ↥I) : Continuous fun z => ∫ y, φ i y * F (z,y) ∂ρ := by
    let G (z : Z) (y : Y) := φ i y * F (z,y)
    have hg : Continuous G.uncurry := ((φ i).continuous.comp continuous_snd).mul hF
    simpa only [Measure.restrict_univ] using!
      continuous_parametric_integral_of_continuous (μ := ρ) hg isCompact_univ
  have hi : Integrable (fun z => ∑ i, |∫ y, φ i y * F (z,y) ∂ρ|) π :=
    (continuous_finsetSum _ fun i _ => (hc i).abs).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hj : Integrable (fun a => |F a|) (π.prod ρ) :=
    hF.abs.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hb : (∫ a, |F a| ∂π.prod ρ) ≤ A + 2 * ε := by
    refine le_trans ?_ (add_le_add (ht φ hφ) le_rfl)
    rw [integral_prod _ hj, ← show (∫ _ : Z, 2 * ε ∂π) = 2 * ε by
      rw [integral_const, probReal_univ, one_smul], ← integral_add hi (integrable_const _)]
    exact integral_mono hj.integral_prod_left (hi.add (integrable_const _)) fun z =>
      hφ.approximate ρ (continuous_curry z hF) (fun i => F (z,i.val))
        (fun i y hy => hu i y hy z)
  unfold ε at hb
  linarith only [h, hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Recover
end
