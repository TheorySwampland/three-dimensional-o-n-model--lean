module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Observable
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.TorusProfile

/-! Comparison on the diagonal double cover. The angle merge retains
the additive contribution of the second lift. It also gives a crude
factor of two, used only to bound the supremum over axial values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Spectral

open Critical
open UnitAddTorus
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive)

open Real Set

variable {ρ : ProbabilityMeasure FrequencyTorus} {F : FrequencyTorus → ℝ}

def DiagonalOrder (F : FrequencyTorus → ℝ) : Prop :=
  ∀ e : Equiv.Perm (Fin 3), ∀ᵐ z ∂frequencyHaar.prod phaseHaar,
    normalAngle e z.1 < normalAngle e (diagonalSlide e z) →
      liftedSum e F (diagonalSlide e z) ≤ liftedSum e F z.1

theorem DiagonalOrder.compare (h : DiagonalOrder F) (hr : RegularSpectrum ρ F)
    (e : Equiv.Perm (Fin 3)) {p q : FrequencyTorus}
    (hp : p ∈ offAxes) (hp' : aliasFrequency e p ∈ offAxes)
    (hq : q ∈ offAxes) (hq' : aliasFrequency e q ∈ offAxes)
    (h₁ : p (e 0) + p (e 1) = q (e 0) + q (e 1)) (h₂ : p (e 2) = q (e 2))
    (hlt : normalAngle e p < normalAngle e q) :
    F q ≤ F p + F (aliasFrequency e p) := by
  obtain ⟨t,rfl⟩ := exists_diagonalSlide e h₁ h₂
  have hl : ContinuousAt (fun z => liftedSum e F (diagonalSlide e z)) (p,t) :=
    (hr.continuousAt_liftedSum e hq hq').comp (continuous_diagonalSlide e).continuousAt
  have hu : ContinuousAt (fun z : FrequencyTorus × UnitAddCircle => liftedSum e F z.1) (p,t) :=
    ContinuousAt.comp (g := liftedSum e F) (f := Prod.fst) (x := (p,t))
      (hr.continuousAt_liftedSum e hp hp') continuous_fst.continuousAt
  have he := le_of_ae_at hl hu
    (((continuous_normalAngle e).comp continuous_fst).continuousAt.eventually_lt
      ((continuous_normalAngle e).comp (continuous_diagonalSlide e)).continuousAt hlt) (h e)
  exact (le_add_of_nonneg_right (hr.nonneg _)).trans he

variable {a b c d : ℝ}

theorem DiagonalOrder.merge (h : DiagonalOrder F) (hr : RegularSpectrum ρ F)
    (e : Equiv.Perm (Fin 3)) (hc : c ∈ Ioc (0:ℝ) 1)
    (hab : a+b ≤ 1) (hd : 0 < d) (ha : d < a) (hb : d < b) :
    F (phaseTriple e (a+b-d) d c) ≤
      F (phaseTriple e a b c) + F (aliasFrequency e (phaseTriple e a b c)) := by
  have ha' : a ∈ Ioc (0:ℝ) 1 := ⟨hd.trans ha,by linarith⟩
  have hb' : b ∈ Ioc (0:ℝ) 1 := ⟨hd.trans hb,by linarith⟩
  have hx : a+b-d ∈ Ioc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hd' : d ∈ Ioc (0:ℝ) 1 := ⟨hd,ha.le.trans ha'.2⟩
  refine h.compare hr e (phaseTriple_offAxes e ha' hb' hc)
    (phaseTriple_alias_offAxes e ha' hb' hc) (phaseTriple_offAxes e hx hd' hc)
    (phaseTriple_alias_offAxes e hx hd' hc) ?_ ?_ ?_
  · simp [phaseTriple,← toPhase_add]
  · simp [phaseTriple]
  · rw [phaseTriple_normal e ha' hb',phaseTriple_normal e hx hd',
      abs_of_pos (by linarith : 0 < a+b-d-d)]
    exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem DiagonalOrder.merge_le_twice (h : DiagonalOrder F) (hr : RegularSpectrum ρ F)
    (e : Equiv.Perm (Fin 3)) (hc : c ∈ Ioc (0:ℝ) 1)
    (hab : a+b ≤ 1) (hd : 0 < d) (ha : d < a) (hb : d < b) :
    F (phaseTriple e (a+b-d) d c) ≤ 2 * F (phaseTriple e a b c) := by
  have ha' : a ∈ Ioc (0:ℝ) 1 := ⟨hd.trans ha,by linarith⟩
  have hb' : b ∈ Ioc (0:ℝ) 1 := ⟨hd.trans hb,by linarith⟩
  rw [two_mul]
  exact (h.merge hr e hc hab hd ha hb).trans (add_le_add_right
    (hr.antitone (phaseTriple_alias_offAxes e ha' hb' hc) (phaseTriple_offAxes e ha' hb' hc)
      (phaseTriple_alias_angle e ha' hb' c)) _)

end Spectral

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
