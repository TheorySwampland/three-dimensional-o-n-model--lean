module

public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Reference
public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Row
public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Free
public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Phase

/-! Read the spins on the observation set from the projection and the
angles in its thickening, os/vector/bridge.md, lines 21–34 and 61. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation

open MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Activation (Record pr)

variable {N : ℕ+} {i j : Fin N} {B D : Finset Site}

def rowTest (hij : i ≠ j) (g : B ⊆ D) (F : C(Pattern N B, ℝ)) (U : Record i j) :
    C(↥D → Circle, ℝ) :=
  ⟨fun z => F (fun x => Charge.joinSpin hij (U x.val, z ⟨x.val,g x.property⟩)),
    F.continuous.comp (continuous_pi fun x => (Charge.continuous_joinSpin hij).comp
      (continuous_const.prodMk (continuous_apply (⟨x.val,g x.property⟩ : ↥D))))⟩

theorem rowTest_eq_sampleTest (hij : i ≠ j) (g : B ⊆ D) (F : C(Pattern N B, ℝ))
    (U : Record i j) : rowTest hij g F U = Patch.sampleTest hij D (observe F) U := by
  ext z
  simp only [rowTest, Patch.sampleTest, observe, ContinuousMap.coe_mk]
  refine congrArg F (funext fun x => ?_)
  rw [Amplitude.updateSample, fillRegion, dite_eq_left (g x.property)]
  rfl

theorem rowTest_congr (hij : i ≠ j) (g : B ⊆ D) (F : C(Pattern N B, ℝ))
    {U V : Record i j} (he : ∀ x ∈ B, U x = V x) : rowTest hij g F U = rowTest hij g F V := by
  ext z
  simp only [rowTest, ContinuousMap.coe_mk]
  refine congrArg F (funext fun x => ?_)
  rw [he x.val x.property]

namespace AngleLaw

variable (P : AngleLaw i j D)

def readout (hij : i ≠ j) (g : B ⊆ D) (F : C(Pattern N B, ℝ)) (U : Record i j) : ℝ :=
  ∫ z, rowTest hij g F U z * P.density U z ∂XY.product (↥D)

theorem continuous_readout (hij : i ≠ j) (g : B ⊆ D) (F : C(Pattern N B, ℝ)) :
    Continuous (P.readout hij g F) := by
  unfold readout
  simp only [rowTest_eq_sampleTest]
  exact P.continuous_inner hij (observe F)

theorem readout_nonneg (hij : i ≠ j) (g : B ⊆ D) {F : C(Pattern N B, ℝ)}
    (hF : ∀ z, 0 ≤ F z) (U : Record i j) : 0 ≤ P.readout hij g F U :=
  integral_nonneg fun z => mul_nonneg (hF _) (P.pos U z).le

theorem integral_readout (hij : i ≠ j) (g : B ⊆ D)
    (μ : ProbabilityMeasure (SpinConfiguration N)) (F : C(Pattern N B, ℝ)) :
    (∫ σ, P.readout hij g F (pr i j σ) ∂μ.toMeasure) =
      ∫ z, F z ∂(rowLaw B (P.update hij μ)).toMeasure := by
  rw [integral_rowLaw]
  simp only [readout, rowTest_eq_sampleTest]
  exact (P.integral_update hij μ (observe F)).symm

end AngleLaw

theorem free_readout_congr (hij : i ≠ j) (g : B ⊆ D) (β : ℝ) (F : C(Pattern N B, ℝ))
    {U V : Record i j} (he : ∀ x ∈ D, U x = V x) :
    (freeAngles i j β D).readout hij g F U = (freeAngles i j β D).readout hij g F V := by
  have hl : ∀ x ∈ D, Amplitude.length U x = Amplitude.length V x :=
    fun x hx => congrArg Charge.discRadius (he x hx)
  rw [AngleLaw.readout, AngleLaw.readout, rowTest_congr hij g F (fun x hx => he x (g hx)),
    freeAngles_congr β hl]

theorem wired_readout_congr (hij : i ≠ j) (g : B ⊆ D) (β : ℝ) (F : C(Pattern N B, ℝ))
    {U V : Record i j} (he : ∀ x ∈ neighborhood D, U x = V x) :
    (wiredAngles hij β D).readout hij g F U = (wiredAngles hij β D).readout hij g F V := by
  have hl : ∀ x ∈ neighborhood D, Amplitude.length U x = Amplitude.length V x :=
    fun x hx => congrArg Charge.discRadius (he x hx)
  rw [AngleLaw.readout, AngleLaw.readout,
    rowTest_congr hij g F (fun x hx => he x (subset_neighborhood D (g hx)))]
  exact Strip.wiredAngles_congr hij β hl _

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation
end
end
