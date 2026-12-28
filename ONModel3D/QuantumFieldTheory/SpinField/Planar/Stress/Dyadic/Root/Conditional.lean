module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Restore

/-! Restricting to the event of a marked center retains the reflection
of the whole plan. Restoring its intensity recovers each incoming term
in the original probability law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open NonGaussian

namespace Nets

variable (N : Nets) (b : Bool)

theorem palmLaw_ac : (N.palmLaw b).toMeasure ≪ law.toMeasure := by
  intro A hA
  change ((ENNReal.ofReal (N.intensity b))⁻¹ • law.toMeasure.restrict (N.gate b)) A = 0
  have hz : law.toMeasure.restrict (N.gate b) A = 0 := by
    exact le_antisymm ((Measure.restrict_le_self (s := N.gate b) _).trans_eq hA) bot_le
  rw [smul_apply, smul_eq_mul, hz, mul_zero]

theorem gate_flip : flip ⁻¹' (N.gate b) =ᵐ[law.toMeasure] N.gate b := by
  filter_upwards [N.anchor_flip] with ω hω
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨-i, ?_⟩
    have he : reverse (b,-i) = (b,i) := Prod.ext rfl (neg_neg i)
    have hn := hω (b,-i)
    rw [he,hi] at hn
    exact neg_eq_zero.mp hn.symm
  · rintro ⟨i,hi⟩
    exact ⟨-i,(hω (b,i)).trans ((congrArg Neg.neg hi).trans neg_zero)⟩

theorem preserving_palm_flip :
    MeasurePreserving flip (N.palmLaw b).toMeasure (N.palmLaw b).toMeasure := by
  have ht := preserving_flip.restrict_preimage (N.measurable_gate b)
  rw [Measure.restrict_congr_set (N.gate_flip b)] at ht
  exact ht.smul_measure _

variable (W : Grid.Window) (ν : Grid.Law) (p : Part)

theorem changes_zero {ω : Sample} (h : ω ∉ N.gate b) (u : Site) :
    N.changes W ν p b ω u = 0 := by
  have he : ((N.overlay W ν p).update b).marks ω 0 = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp (mt (N.mem_gate b ω).mpr h)
  rw [changes,Stage.incoming,show ((N.overlay W ν p).update b).stage.marks ω 0 = ∅ from he,
    Finset.sum_empty]

theorem values_eq_restore :
    ((N.overlay W ν p).update b).stage.values law.toMeasure =
      restore (N.palmLaw b).toMeasure (N.intensity b) (N.changes W ν p b) := by
  funext u σ
  let f (ω : Sample) := N.changes W ν p b ω u σ
  have he : (N.gate b).indicator f = f := by
    funext ω
    by_cases h : ω ∈ N.gate b
    · exact Set.indicator_of_mem h _
    · rw [Set.indicator_of_notMem h]
      exact (congrFun (N.changes_zero b W ν p h u) σ).symm
  change (∫ ω, f ω ∂law.toMeasure) = N.intensity b *
    ∫ ω, f ω ∂(ENNReal.ofReal (N.intensity b))⁻¹ • law.toMeasure.restrict (N.gate b)
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal (N.intensity_pos b).le,
    smul_eq_mul, mul_inv_cancel_left₀ (N.intensity_pos b).ne',
    ← integral_indicator (N.measurable_gate b),he]

theorem changes_reflect (hν : IsFreeBoundaryState betaChi ν) (he : Function.Even W.value)
    (u : Site) :
    ∀ᵐ ω ∂(N.palmLaw b).toMeasure, ∀ σ,
      N.changes W ν p b ω (-u) (σ ∘ Neg.neg) = N.changes W ν p b (flip ω) u σ :=
  (N.palmLaw_ac b).ae_le (N.incoming_flip W hν p he b u)

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
