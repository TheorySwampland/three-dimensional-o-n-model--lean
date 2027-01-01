module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Base

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Measured.Rate
import Mathlib.Tactic.Positivity

/-! Uniform even estimates for any spherical picture with the
measured regular coordinates. Width and shift bounds are picked
before the long stride. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Calibration.High (Supply)
open Network.Eliminate (low)
open Network.Flow.Slot (Mass dimension)
open QFTInfra.Foundation (Point)
open Tower
open Channel
open Coordinate

namespace Measured

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u θ : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)
    (s : Spectrum Q Δ) (hp : 0 ≤ p)

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "B" => X.F.ratio.val
variable {G V W : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a : Projection.Section (Mass X.F u) V)
    (o : Projection.Section (Mass X.F u) W)
    {n m : ℕ} {c R K C : ℝ} {v : Table.Map X.F.Tone}

def Even (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G]
    (R K c C : ℝ) (n : ℕ) (v : Table.Map X.F.Tone) : Prop :=
  ∀ (z : Point 2) (D : Carrier.State E G →L[ℝ] Carrier.State E G), Law X G n v K z D →
  ∀ (i : Carrier.Entry G (Carrier.ingress a o) (repEven X s hp a o) R)
    (j : Carrier.Entry G o.pull ((Carrier.ingress a o).comp (repEven X s hp a o)) R),
    Carrier.Aligned (readEven X s hp a o) (repEven X s hp a o) (moveEven X a o n v z)
      (Carrier.pass i j D) z ((B^n)^(-d)) c C

theorem evenAt {L : evenSpace s hp ≃L[ℝ] evenSpace s hp}
    (g : Gate a o) (hf : a.Fits (evenBand s hp) X.m.Q)
    (w : Band.Sector X a (evenBand s hp) n v L c C) (hd : 3 < d) :
    Even X s hp a o G R K c (Carrier.estimateCost a (evenBand s hp) X.m.S K R) n v := by
  intro z D h i j
  exact Carrier.even i j h (Real.rpow_nonneg (pow_pos X.F.ratio.property _).le _)
    hf X.m.project_S g (lift X a _ w) (inverse X a _ w hd)
    (w.raw z) (w.raw_exact z)
    fun hz => g.near (a.read (evenBand s hp) X.m.Q) (w.raw_apply z) (w.near z hz)

theorem even (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G]
    (R K : ℝ) (hd : 3 < d) (hu : p ≤ 3)
    (g : Gate a o) (hf : a.Fits (evenBand s hp) X.m.Q) :
    ∃ c > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ᶠ n in atTop, ∀ᶠ v in 𝓝 X.base,
      Even X s hp a o G R K c C n v := by
  have he : (1:ℝ)^2 = 1 := by norm_num
  obtain ⟨hl,hr⟩ := Signed.Data.projection_norm (Coordinate.normal s hp) he
  obtain ⟨c,hc,A,_,hw⟩ := Band.sector X a (evenBand s hp) hu hd hf hl hr
    (preserved s hp X he)
  refine ⟨c,hc,Carrier.estimateCost a (evenBand s hp) X.m.S K R,le_max_left ..,?_⟩
  filter_upwards [hw] with n hn
  filter_upwards [hn] with v hv
  obtain ⟨L,⟨w⟩⟩ := hv
  exact evenAt X s hp a o g hf w hd

end Measured

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
