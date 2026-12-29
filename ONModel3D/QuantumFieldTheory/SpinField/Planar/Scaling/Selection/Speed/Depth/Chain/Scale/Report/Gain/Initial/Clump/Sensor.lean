module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Clump.Private
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Compare
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Clump.Private
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Law
import Mathlib.MeasureTheory.Constructions.Projective

/-! The actual chain is the draw of its supported sensor on the true angles. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Clump

open MeasureTheory Finset Reference StatisticalMechanics
open Critical NonGaussian Stress
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Layer.Band Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart Meet.Restart
open Meet.Reading (fiber)
open UniqueCFT.Report (Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A]

def reading {l : ℕ} (P : Recovery.Letter.Sensor A 0 l) : Reference.Sensor Ω A :=
  ⟨P.read, P.measurable⟩

variable [MeasurableSpace A] [MeasurableSingletonClass A]

theorem localMass_depends {l : ℕ} (P : Recovery.Letter.Sensor A 0 l) (V : Finset Site)
    (E : Set (↥V → A)) {D : Finset Site}
    (hD : ∀ i ∈ V, Block.tile 0 l i ⊆ D) :
    DependsOn (localMass (reading P) V E) (D : Set Site) := by
  intro σ τ hστ
  unfold localMass
  have he (s : Ω) :
      (reading P).given s (cylinder (α := fun _ : Site => A) V E) =
        Measure.map V.restrict ((reading P).given s) E :=
    (Measure.map_apply (measurable_restrict V) (Set.toFinite E).measurableSet).symm
  rw [Measure.real_def, Measure.real_def, he, he,
    Reference.Sensor.given_restrict, Reference.Sensor.given_restrict]
  have hread : (fun i : ↥V => (reading P).read σ i.val) = fun i => (reading P).read τ i.val := by
    funext i
    apply Law.ext
    funext a
    exact P.support i.val a (fun j hj => hστ j (hD i.val i.property hj))
  rw [hread]

private theorem letters_ext {p q : Letters A}
    (h : ∀ N (v : Recovery.Letter.Word A N), entries p (box N) v = entries q (box N) v) :
    p = q := by
  have hall (V : Finset Site) (v : ↥V → A) : entries p V v = entries q V v := by
    obtain ⟨N, hN⟩ := (eventually_subset_box V).exists
    change p.toMeasure.real (Meet.Reading.event V v) = q.toMeasure.real (Meet.Reading.event V v)
    rw [← fiber p.toMeasure hN v, ← fiber q.toMeasure hN v]
    exact sum_congr rfl fun w _ => h N w
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_generate_finite (measurableCylinders (fun _ : Site => A))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun s hs => ?_) (by simp)
  obtain ⟨V, E, hE, rfl⟩ := (mem_measurableCylinders _).mp hs
  have hm : p.toMeasure.map V.restrict = q.toMeasure.map V.restrict := by
    apply Measure.ext_of_singleton
    intro v
    rw [Measure.map_apply (measurable_restrict V) (measurableSet_singleton v),
      Measure.map_apply (measurable_restrict V) (measurableSet_singleton v)]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    exact hall V v
  exact ((Measure.map_apply (measurable_restrict V) hE).symm.trans (congrArg (· E) hm)).trans
    (Measure.map_apply (measurable_restrict V) hE)

theorem actual_draw {ν : ProbabilityMeasure Ω} {S : LatticeFamily}
    {J : Type} [Fintype J] {q r m : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d : ℝ} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ)
    (freq : ℝ) (g : J → RealTest) (z t : ℝ) (L n : ℕ) :
    (reading (masked hν hS h hψ (accepted ν g m z t L) freq g m z t L n)).draw ν =
      letters hν S h ψ freq g m z t L n := by
  apply letters_ext
  intro N v
  rw [Reference.Sensor.draw_entries]
  exact mass (accepted ν g m z t L) Tagged.Omit.interior (Tagged.tight h freq hψ)
    hS (boxUnit hν) L ν n N v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Clump
end
