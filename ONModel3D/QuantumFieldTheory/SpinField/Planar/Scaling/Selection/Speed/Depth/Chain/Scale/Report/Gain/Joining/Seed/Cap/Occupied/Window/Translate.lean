module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Projected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Factor

/-! For every retained physical site, translate the actual compact probes first and only then move them into the inversion chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Window

open Finset MeasureTheory StatisticalMechanics Critical Reference
open Equator.Rigid (normalizedLaw)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Translation.Placement (Index Decoder tests Outer install)
open Recovery.Smooth.Exterior.Ball (Compact values)
open Recovery.Letter (Word)
open Joining.Experiment.Reading (shrink)
open QFTInfra.Foundation (Point)
open Inversion (outside decode probe amount)
open scoped Classical

variable {v i : Site} {m n N R K : ℕ} {Δ : ℝ}

def translated (hi : i-v ∉ box (Square.erase K R)) (hk : 2 ≤ K)
    (g : Index) : Compact (Inversion.outside v (Square.size R)) := by
  have he : Recovery.Smooth.Exterior.Ball.origin i = embed i := by
    funext j
    exact one_mul _
  have hl : tsupport ⇑(Reference.translate i g.val) ⊆ Metric.closedBall (embed i) (1/2) := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall,dist_eq_norm]
    by_contra hn
    apply hx
    exact g.property.2 (x-embed i) hn
  refine ⟨Reference.translate i g.val,
    (isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) hl,?_⟩
  intro x hx
  by_contra h
  apply hx
  refine Inversion.far hi (removable hk R) ?_
  rw [he]
  exact hl (subset_tsupport _ h)

def coordinates (Δ : ℝ) (m R : ℕ) (v i : Site) (hk : 2 ≤ K)
    (p : Probe → ℝ) (g : Index) : ℝ :=
  if h : i-v ∉ box (Square.erase K R) then
    decode Δ m (Square.size R) v p (translated h hk g)
  else 0

theorem measurable_coordinates (Δ : ℝ) (m R : ℕ) (v i : Site) (hk : 2 ≤ K) :
    Measurable (coordinates Δ m R v i hk) := by
  apply Measurable.of_eval
  intro g
  by_cases h : i-v ∉ box (Square.erase K R)
  · simp only [coordinates,dite_eq_left h]
    exact (measurable_pi_apply (translated h hk g)).comp (Inversion.measurable_decode ..)
  simp only [coordinates,dite_eq_right h]
  exact measurable_const

theorem coordinates_center (hk : 2 ≤ K) (hi : i-v ∉ box (Square.erase K R))
    (Δ : ℝ) (m : ℕ) (ω : Field 2) :
    coordinates Δ m R v i hk
      (Reflection.read (reflectedAt Δ) (center Δ m (Square.size R) v ω)) =
    values tests ((shrink Δ m ω).comp (Reference.translate i)) := by
  funext g
  rw [coordinates,dite_eq_left hi,Inversion.decode_center]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Window
end
