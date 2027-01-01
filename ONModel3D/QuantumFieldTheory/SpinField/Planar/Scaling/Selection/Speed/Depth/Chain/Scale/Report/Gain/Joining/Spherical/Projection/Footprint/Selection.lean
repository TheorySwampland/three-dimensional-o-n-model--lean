module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Footprint.Coupled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Footprint.Allowance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro.Dilate
import Mathlib.Tactic.Linarith

/-! Choose one analytic packet for all microscopic cells. The
basis change is the radial action of the pitch ratio and is
inverted once on input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open QFTInfra.Foundation (Point radius)
open Atlas (Space)
open MeasureTheory Set Metric
open scoped ENNReal

namespace Footprint

open Network Network.Flow Letter.Period.Magnetic
open Critical (Spacing)
open Registration
open Registration.Arm (Anchor)
open Mixed (Graph)

variable {κ : Type} {F F' : Frame κ} {u s K C ε : ℝ}
    {v : Space} {ρ a : Spacing} {M : Model F}

open Atlas.Column
open Calibration.High (Supply)
open Network.Eliminate (low)
open Mark (negative)
open Mark.Orbit (push)
open Stress.Insertion.Radial (UnitRadius)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {X : Supply κ Q Δ p d u η} {t : Atlas.Column.Kit X.F u Δ η}
    {c : Atlas.Column.Selected X t} {sp : Spectrum Q Δ}

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

local notation "U" => low Q Δ p
local notation "E" => Slot.Mass X.F u

private theorem pre {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (J : A →L[ℝ] A)
    {y : ℝ → A →L[ℝ] B} (h : AnalyticAt ℝ y Δ) :
    AnalyticAt ℝ (fun δ => (y δ).comp J) Δ :=
  (((ContinuousLinearMap.compL ℝ A A B).flip J).analyticAt _).comp h

structure SeedPair (M : Model F) (sp : Spectrum Q Δ) (c : Atlas.Column.Selected X t)
    (s : ℝ) where
  a : Spacing
  narrow : Narrow M X.F s a
  C : ℝ
  θ : Wide
  fee : Price M X.F C θ.val
  cost : X.F.cost ≤ C
  wide : η.val ≤ θ.val
  scale : UnitRadius s
  sample : ℝ → U →L[ℝ] E
  analytic : AnalyticAt ℝ sample Δ
  project : ∀ x, X.m.Q (Micro.reweight cost wide (sample Δ x)) = x
  prepare : ∀ᶠ δ in 𝓝 Δ, (∀ x,
    Micro.Paired η narrow.protect scale.2 a narrow.small narrow.tuned C θ.val δ
      (c.injection δ ((Micro.action sp p scale).symm x)) (sample δ x)) ∧
    ((∀ w : E, X.m.Q (push negative w) = Coordinate.spin sp p (X.m.Q w)) →
      ∀ x, push negative (sample δ x) = sample δ (Coordinate.spin sp p x))

variable (M sp c)

theorem select (hF : F.period = X.F.period) (hr : F.ratio.val = X.F.ratio.val)
    (hw : 32^3*M.loss ≤ 1)
    (hσ : Letter.Period.Magnetic.Placement.loss X.F (32^3*M.loss) ≤ t.σ)
    (hs : 0 < s) (hs' : s ≤ 1/8) :
    Nonempty (SeedPair M sp c s) := by
  obtain ⟨a,ha⟩ := narrow M X.F hF X.h.fit.pos hs hs'
  let θ : Wide := ⟨max η.val (32^3*M.loss),η.property.1.trans (le_max_left ..),
    max_le η.property.2 hw⟩
  have hθ : η.val ≤ θ.val := le_max_left ..
  have hcost : Letter.Period.Magnetic.Placement.loss X.F θ.val ≤ t.σ := by
    change Letter.Period.Magnetic.Placement.loss X.F (max η.val (32^3*M.loss)) ≤ _
    rcases max_choice η.val (32^3*M.loss) with he|he
    · rw [he]; exact t.loss
    rw [he]; exact hσ
  let B := max M.cost X.F.cost
  have hB : X.F.cost ≤ B := le_max_right ..
  have hscale : UnitRadius s := ⟨hs,by linarith only [hs']⟩
  let R := Micro.action sp p hscale
  obtain ⟨y,hy,hq,hm⟩ := Micro.joint c ha.protect hscale.2 a ha.small ha.tuned R
    (fun w hw => Micro.dilate X sp hscale w a ha.small ha.tuned hw) B θ hB hθ hcost
  let J := (ContinuousLinearMap.compL ℝ (low Q Δ p) (low Q Δ p) E).flip R.symm.toContinuousLinearMap
  refine ⟨⟨a,ha,B,θ,⟨hr,le_max_left ..,le_max_right ..⟩,hB,hθ,hscale,
    fun δ => J (y δ),pre R.symm.toContinuousLinearMap hy,?_,?_⟩⟩
  · exact fun x => (hq (R.symm x)).trans (R.apply_symm_apply x)
  filter_upwards [hm] with δ hδ
  refine ⟨fun x => hδ.1 (R.symm x),fun h x => ?_⟩
  have he : Coordinate.spin sp p (R.symm x) = R.symm (Coordinate.spin sp p x) := by
    apply R.injective
    rw [R.apply_symm_apply]
    exact (Micro.spin sp p hscale _).symm.trans (congrArg (Coordinate.spin sp p) (R.apply_symm_apply x))
  exact (hδ.2 _ h _).trans (congrArg (y δ) he)

end Footprint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
