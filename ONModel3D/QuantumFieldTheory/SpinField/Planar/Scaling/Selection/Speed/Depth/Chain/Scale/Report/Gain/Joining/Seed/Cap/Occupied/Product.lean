module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Copies

/-! Compute the doubled partition by conditioning on the field and
separating the two disjoint sets of private coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open MeasureTheory StatisticalMechanics Critical Filter
open Planar.Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Joining.Experiment.Reading (shrink)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Translation.Placement (install Outer margin)
open Meet.Restart (Tight)
open Planar.Recovery.Smooth.Exterior (information)
open Equator.Rigid (normalizedLaw)
open Translation (Tilt)

variable {A : Type} [Fintype A] {m n R N r : ℕ} {v : Site} {Δ τ : ℝ}
    {Y : Reader (Word A m)} {μ : FieldLaw 2} {Z : Finset Site}


variable (U : Sensor (Probe → ℝ) (Word A m)) (e : Bool × Site ↪ Site)

variable [MeasurableSpace A] [MeasurableSingletonClass A] (T : Tilt (Word A m))

def row (Z : Finset Site) (τ : ℝ) (p : Probe → ℝ) :=
  ∏ i ∈ Z, (U.read p i).mean (fun a => (1+T.u i a τ).re)

omit [MeasurableSingletonClass A] in
theorem row_measurable (Z : Finset Site) (τ : ℝ) : Measurable (row U T Z τ) :=
  Finset.measurable_fun_prod _ fun i _ =>
    Finset.measurable_fun_sum _ fun a _ => (U.measurable i a).mul measurable_const

omit [MeasurableSingletonClass A] in
theorem row_center {B : Sensor (Field 2) (Word A m)}
    (h : ∀ i ∈ T.zone \ StatisticalMechanics.move v (box r), ∀ ω,
      U.read (Reflection.read (reflectedAt Δ) (center Δ m R v ω)) i =
        B.read (shrink Δ m ω) i) (τ : ℝ) (ω : Field 2) :
    active T τ B v r (shrink Δ m ω) =
      row U T (T.zone \ StatisticalMechanics.move v (box r)) τ
        (Reflection.read (reflectedAt Δ) (center Δ m R v ω)) := by
  exact prod_congr rfl fun i hi => by rw [h i hi]

theorem rows (ω : Field 2) :
    full (two U e T μ Δ Z) τ (both U e Δ) ω =
      row U T Z τ (Reflection.read (reflectedAt Δ) ω) *
      row U T Z τ (Reflection.read direct ω) := by
  let f := fun i => ((both U e Δ).read ω i).mean
    (fun a => (1+(two U e T μ Δ Z).u i a τ).re)
  change (∏ i : ↥(copyZone e Z), f i.val) = _
  rw [prod_coe_sort _ f,copyZone,prod_map,prod_product]
  have he (b : Bool) :
      (∏ i ∈ Z, f (e (b,i))) =
        row U T Z τ (Reflection.read (if b then reflectedAt Δ else direct) ω) := by
    refine prod_congr rfl fun i hi => ?_
    unfold f
    simp_rw [both_at,two_at U e T b hi]
  rw [Fintype.prod_bool,he,he]
  simp

theorem paired_partition (h : Translation.Positive T τ) (hs : Z ⊆ T.zone) :
    common (row U T Z τ) μ Δ = ((two U e T μ Δ Z).partition τ).re := by
  rw [uncut (μ := μ) (B := both U e Δ) rfl (two_positive U e T h hs)]
  exact integral_congr_ae (.of_forall fun ω => (rows U e T ω).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end
