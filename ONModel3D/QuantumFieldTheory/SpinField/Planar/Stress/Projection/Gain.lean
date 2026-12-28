module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Odd
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Predict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

/-!
# The strict mirror gain from the physical white panel
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement


open Critical NonGaussian MeasureTheory Filter
open Scaling.Equator.Window

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- The rectangular-record estimate for the entropy table of the actual
two-color Gaussian observation in point susceptibility units. -/
def PanelStep (hν : IsFreeBoundaryState betaChi ν) : Prop :=
  ∀ m : ℕ, ∃ d : Ramp.Rate, ∀ᶠ r : ℕ in atTop, ∀ c : Site,
    ∀ K : Finset (Site × Site), K.card ≤ m →
      Ramp.Step d (Ramp.White.table hν (susceptibility ν r)) c r (K.biUnion Report.Layer.rect)

theorem singleBox_of_step (hν : IsFreeBoundaryState betaChi ν)
    {η L : ℝ} (hη : 0 < η) (hL : 0 < L)
    (hg : ∀ R, Charge.Regular (boxSum ν) (3/2+η) L R) (hs : PanelStep hν) :
    Report.SingleBox ν :=
  Report.White.single_of_regular hν hη hL hg (Report.White.predict_of_step hν hs)

theorem oddGain_of_regular (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    {η L : ℝ} (hη : 0 < η) (hL : 0 < L)
    (hg : ∀ R, Charge.Regular (boxSum ν) (3/2+η) L R) (hs : PanelStep hν) :
    ∃ ε C : ℝ, 0 < ε ∧ ε < 1/2 ∧ 0 < C ∧ OddGain ν ε C :=
  oddGain_of_singleBox hν ht (singleBox_of_step hν hη hL hg hs)

theorem oddGain_of_charge_axis (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) {a : ℝ} (ha : 0 < a)
    (hc : ∀ᶠ j : ℕ in atTop, a * Charge.mass ν (2^j) ≤
      ((2 : ℝ)^j)^3 * Charge.axial ν (2^j)) (hs : PanelStep hν) :
    ∃ ε C : ℝ, 0 < ε ∧ ε < 1/2 ∧ 0 < C ∧ OddGain ν ε C := by
  obtain ⟨δ,A,hδ,hA,hg⟩ := Scaling.Record.Axis.charge_records hν ha hc
  obtain ⟨η,B,_,hη,_,hB,_,hl,_⟩ :=
    Scaling.Record.Axis.both_of_charge_history hν hδ hA (Eventually.of_forall hg)
  exact oddGain_of_regular hν ht hη hB hl hs

open Critical.Interaction Scaling QFTInfra.Field.CorrelationFunction

/-- The scaling limit already determines the susceptibility exponent
needed for the one-box observation. -/
theorem oddGain_of_step (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    {S : LatticeFamily} {z : Spacing → Spacing} {μ : FieldLaw 2} {Δ : ℝ}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hs : PanelStep hν) :
    ∃ ε C : ℝ, 0 < ε ∧ ε < 1/2 ∧ 0 < C ∧ OddGain ν ε C := by
  obtain ⟨η,L,hη,hL,hg⟩ := strict_regular hν hS h
  exact oddGain_of_regular hν ht hη hL hg hs

/-- Both estimates use one critical state and one limiting magnetic normalization. -/
theorem PanelStep.gains {hν : IsFreeBoundaryState betaChi ν} (hs : PanelStep hν)
    (ht : Current.BoundedTwist) {S : LatticeFamily} {z : Spacing → Spacing}
    {μ : FieldLaw 2} {Δ : ℝ} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    ∃ a b C D : ℝ, 0 < a ∧ 0 < b ∧ 0 < C ∧ 0 < D ∧ OddGain ν a C ∧ EvenGain ν b D := by
  obtain ⟨a,C,ha,_,hC,ho⟩ := oddGain_of_step hν ht hS h hs
  obtain ⟨b,D,hb,hD,he⟩ := evenGain hν ht
  exact ⟨a,b,C,D,ha,hb,hC,hD,ho,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement
end
