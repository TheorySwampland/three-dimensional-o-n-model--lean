module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Known
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Shift
import Mathlib.Tactic.Linarith

/-! A letter law which is read from the true spins by one repeated
sensor. Expectations over the spins and finitely many letters are
those of the finite word and its posterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian Reference
open Stress.Fixed.Gap.Report (Test)
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart (Repeated)
open Spin (joint letter)
open scoped Classical ProbabilityTheory
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {L : ℕ} {ν : ProbabilityMeasure Ω} {p : Letters A} {P : Sensor A 0 L} {κ δ : ℝ}

/-- The sensor as a private reading of the spins at each site. -/
def reader (P : Sensor A 0 L) : Reference.Sensor Ω A := ⟨P.read,P.measurable⟩

structure Reported (ν : ProbabilityMeasure Ω) (p : Letters A) (P : Sensor A 0 L) (κ δ : ℝ) :
    Prop where
  draw : (reader P).draw ν = p
  small : ∀ n ≥ 4, P.Small n (domain n) δ
  repeated : Repeated L P.read
  positive : 0 < κ
  one : κ ≤ 1
  floor : Floor P κ

/-- The law of the letters in a box. -/
def words (p : Letters A) (n : ℕ) : Measure (Word A n) := p.toMeasure.map (box n).restrict

instance (p : Letters A) (n : ℕ) : IsProbabilityMeasure (words p n) :=
  (Measure.isProbabilityMeasure_map_iff (Finset.measurable_restrict _).aemeasurable).mpr inferInstance

omit [Fintype A] in
theorem words_atom (p : Letters A) {n : ℕ} (y : Word A n) :
    (words p n).real {y} = entries p (box n) y :=
  map_measureReal_apply (Finset.measurable_restrict _) (measurableSet_singleton _)

omit [Fintype A] [MeasurableSingletonClass A] in
theorem measurable_reading (n : ℕ) :
    Measurable fun q : Ω × (Site → A) => ((box n).restrict (π := fun _ => A) q.2,q.1) :=
  ((Finset.measurable_restrict _).comp measurable_snd).prodMk measurable_fst

namespace Reported

theorem mass (h : Reported ν p P κ δ) (n : ℕ) (y : Word A n) : P.mass ν y = entries p (box n) y := by
  rw [← h.draw,Reference.Sensor.draw_entries]
  rfl

theorem records (h : Reported ν p P κ δ) (n : ℕ) : P.Records ν (words p n) := fun y =>
  (words_atom p y).trans (h.mass n y).symm

theorem entries_pos (h : Reported ν p P κ δ) (S : Finset Site) (x : ↥S → A) : 0 < entries p S x := by
  have hl : Lower p κ := by
    rw [← h.draw]
    exact Reference.Sensor.lower _ ν h.positive.le fun σ i a => h.floor σ i a
  exact (pow_pos h.positive _).trans_le (hl.entries S x)

theorem given_words (P : Sensor A 0 L) (σ : Ω) (n : ℕ) :
    ((reader P).given σ).map (box n).restrict = P.draw n σ := by
  have h₁ : IsProbabilityMeasure (((reader P).given σ).map
      ((box n).restrict (π := fun _ => A))) :=
    (Measure.isProbabilityMeasure_map_iff (Finset.measurable_restrict _).aemeasurable).mpr inferInstance
  refine Measure.ext_of_singleton fun y => ?_
  refine (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
  rw [P.draw_mass,map_measureReal_apply (Finset.measurable_restrict _) (measurableSet_singleton _)]
  refine (congrArg ENNReal.toReal ((reader P).given_cylinder σ (box n) y)).trans ?_
  exact ENNReal.toReal_ofReal (P.weight_pos y σ).le

/-- Expectations of the spins and of the letters in one box. -/
theorem integral (h : Reported ν p P κ δ) {n : ℕ} {F : Word A n × Ω → ℝ} {B : ℝ} (hF : Test F B) :
    (∫ q, F ((box n).restrict q.2,q.1) ∂joint (reader P) ν) =
      ∫ q, F q ∂words p n ⊗ₘ P.posterior ν n := by
  have hI := (hF.comp (measurable_reading (A := A) n)).integrable (joint (reader P) ν)
  rw [(h.records n).average hF]
  refine (Measure.integral_compProd hI).trans ?_
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change (∫ w, F ((box n).restrict w,σ) ∂(reader P).given σ) = ∫ y, F (y,σ) ∂P.draw n σ
  rw [← given_words]
  have hs : Measurable fun y : Word A n => F (y,σ) := hF.1.comp measurable_prodMk_right
  exact (integral_map (φ := (box n).restrict (π := fun _ => A)) (f := fun y => F (y,σ))
    (Finset.measurable_restrict _).aemeasurable hs.aestronglyMeasurable).symm

end Reported

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
