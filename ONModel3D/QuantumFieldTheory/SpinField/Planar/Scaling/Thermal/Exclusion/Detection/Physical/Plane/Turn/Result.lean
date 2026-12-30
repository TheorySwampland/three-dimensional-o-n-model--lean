module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Margin.Choice

/-! Predictions on the exact square and the exact ring are strongly
magnetic in a common open box. Thus a weak-zero comparison for each
individual pair of symbols suffices for every randomized inner report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory Critical Uniqueness StatisticalMechanics
open Stiffness.Markov (reindex reindex_symm)
open NonGaussian (betaChi)
open Selection.Network.Eliminate.Origin.Outside (turn turn_preserving)
open Wall (vacuum)
open Wall.Separation (Window)
open Wall.Separation.Patch
open QFTInfra.Foundation Recovery
open Recovery.Plane (Realization Transports)
open Recovery.Strong.Mesh (field)
open Collar (Sample Reads Near Forecast score table)
open scoped Topology BoundedContinuousFunction

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {t c : ℝ} {b : ℕ → ℕ}
    {h : Realizes ν S p u Q} {K V : Set (Point 2)}
    {ι Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {U : Ultrafilter ι} {j : ι → ℕ}
    {D : ℕ → Set Site} {R : ι → Set Site} {τ : Field 2 ≃ᵐ Field 2}
    {F : Field 2 →ᵇ ℝ}
open Metric (closedBall ball)
open Wall (Pair)
open Wall.Separation (fieldMeasure)
open Margin (Passes flag)

variable {w s : ℝ} {P : ι → Pair}

def vicinity (t w : ℝ) := ball (center t) (4*w)

def zone (h : Realizes ν S p u Q) (t w : ℝ) := table h (vicinity t w)

theorem Regular.predict (hs : Regular Q w s) (hw : 0 < w) (ht : 16*w < t)
    (hs' : outsideRadius w s < 3*w)
    (r : Sample h ρ π G) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2)) (hj : Tendsto j (U : Filter ι) atTop) :
    Forecast h U j t (face h t w s ∘ j) (zone h t w ∘ j) ∧
    Recovers h U j t (ring h t w s ∘ j) (zone h t w ∘ j) := by
  have ht' : 0 < t := by linarith
  let K := closedBall (center t) (3*w)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hv : K ⊆ vicinity t w := Metric.closedBall_subset_ball (by linarith)
  have hf : Near h U j K (face h t w s ∘ j) := by
    intro d hd
    filter_upwards [hj.eventually (face_small h ht' hw hs')] with a ha
    exact Set.Subset.trans ha (Set.preimage_mono (Metric.self_subset_thickening hd _))
  have hr : Near h U j K (ring h t w s ∘ j) := by
    intro d hd
    filter_upwards [hf d hd] with a ha
    exact (ring_subset h t w s _).trans ha
  have he : ∀ᶠ i in (U : Filter ι), table h (vicinity t w) (j i) ⊆ (zone h t w ∘ j) i :=
    .of_forall fun _ => Set.Subset.rfl
  exact ⟨hs.forecast hw r hν hS hQ hj (level_limit h ht') 0 hf hK
      Metric.isOpen_ball hv (band hw ht) he,
    (hs.forecast hw r hν hS hQ hj (level_limit h ht') 2 hr hK
      Metric.isOpen_ball hv (band hw ht) he).recovers⟩

theorem Regular.inner {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hs : Regular Q w s) (hw : 0 < w) (ht : 16*w < t)
    (hs' : outsideRadius w s < 3*w)
    (r : Sample h ρ π G) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2)) (hj : Tendsto j (U : Filter ι) atTop)
    (hm : ∀ᶠ i in (U : Filter ι), 0 < ((fieldMeasure (P i)).mass : ℝ))
    {key : ι → Ω → α} (hx : ∀ i, Measurable (key i))
    (hp : ∀ k, Passes h U j (face h t w s ∘ j) P (flag key k))
    {y : ι → α → ℝ} (hy : ∀ i k, y i k ∈ Set.Icc (0:ℝ) 1) :
    InnerDensity h U j t (face h t w s ∘ j) (sourceScale ∘ P)
      (fun i σ => unitSource (P i) σ * y i (key i σ)) := by
  classical
  refine Margin.outcome hp ?_ hy r hν hS hj (hs.predict hw ht hs' r hν hS hQ hj).1 hm
  intro k i
  refine ⟨Measurable.ite ((hx i) (measurableSet_singleton k))
    measurable_const measurable_const,fun σ => ?_⟩
  unfold flag
  split <;> simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
