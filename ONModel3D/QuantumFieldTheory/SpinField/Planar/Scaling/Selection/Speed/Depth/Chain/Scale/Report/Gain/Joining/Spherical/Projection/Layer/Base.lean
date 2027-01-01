module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Even
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Result
import Mathlib.Tactic.Positivity

/-! Read the centered even sector while retaining the empty graph in
the activity space. The radius and the constants are chosen before
the block length and before the perturbation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Critical Network Network.Flow
open Network.Flow.Slot (Mass)
open Network.Eliminate (low)
open Calibration.High (Supply)
open QFTInfra.Foundation (Point)

namespace Channel

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u θ : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)
    (s : Spectrum Q Δ) (hp : 0 ≤ p)

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

open Coordinate

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a : Projection.Section (Mass X.F u) V)
    (o : Projection.Section (Mass X.F u) W)

abbrev evenSpace : Type := (Coordinate.radial s hp).space 1

instance (priority := high) evenNorm : NormedAddCommGroup (evenSpace s hp) :=
  inferInstanceAs (NormedAddCommGroup ↥((Coordinate.radial s hp).space 1))

instance (priority := high) evenStructure : NormedSpace ℝ (evenSpace s hp) :=
  inferInstanceAs (NormedSpace ℝ ↥((Coordinate.radial s hp).space 1))

instance (priority := high) evenModule : Module ℝ (evenSpace s hp) :=
  (evenStructure s hp).toModule

instance (priority := high) evenAction : SMul ℝ (evenSpace s hp) :=
  (evenStructure s hp).toSMul

abbrev evenBand : Projection.Section (low Q Δ p) (evenSpace s hp) := (Coordinate.radial s hp).projection 1 (by norm_num)

abbrev readEven := Tower.Gate.low a o (a.read (evenBand s hp) X.m.Q)
abbrev repEven := Tower.Gate.rep a o (a.insert (evenBand s hp) X.m.S)

def moveEven (n : ℕ) (v : Table.Map X.F.Tone) (z : Point 2) :=
  Tower.Gate.send a o (Band.deliver X n v z)

theorem even (hd : 3 < d) (hu : p ≤ 3)
    (g : Tower.Gate a o) (hf : a.Fits (evenBand s hp) X.m.Q) :
    ∃ c > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ᶠ n in atTop, ∀ᶠ v in 𝓝 X.base,
      ∀ b : ℕ, (b:ℝ) = X.F.ratio.val^n →
        Tower.Realizes (E := evenSpace s hp) b d c C (readEven X s hp a o) (repEven X s hp a o)
          (moveEven X a o n v) := by
  have he : (1:ℝ)^2 = 1 := by norm_num
  obtain ⟨hl,hr⟩ := Signed.Data.projection_norm (Coordinate.normal s hp) he
  obtain ⟨c,hc,K,hK,hw⟩ := Band.sector X a (evenBand s hp) hu hd hf hl hr
    (preserved s hp X he)
  refine ⟨c,hc,Tower.Gate.price a o K,le_max_left ..,?_⟩
  filter_upwards [hw] with n hn
  filter_upwards [hn] with v hv b hb
  obtain ⟨R,⟨w⟩⟩ := hv
  exact Band.whole X a (evenBand s hp) o g hf w hK hb

end Channel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
