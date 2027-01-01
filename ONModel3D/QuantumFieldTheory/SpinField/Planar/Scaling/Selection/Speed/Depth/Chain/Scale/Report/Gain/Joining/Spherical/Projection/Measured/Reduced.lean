module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Measured.Odd
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Set the residual cost independently of the width and the
chosen measured table within its finite-step neighbourhood. -/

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

variable [FiniteDimensional ℝ (low Q Δ Δ)]

theorem odd (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G]
    (R K : ℝ) (hd : 3 < d) (hu : p ≤ 3) (hΔ : Δ ≤ p)
    (hg : Supply.Gap θ Q Δ d) (hγ : Δ + 4*θ ≤ d)
    (hf : a.Fits (First.off s hp) X.m.Q) :
    ∃ c > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ᶠ n in atTop, ∀ᶠ v in 𝓝 X.base,
      Odd X s hp a G θ R K c C n v := by
  have he : (-1:ℝ)^2 = 1 := by norm_num
  obtain ⟨hl,hr⟩ := Signed.Data.projection_norm (Coordinate.normal s hp) he
  obtain ⟨c,hc,A,_,hw⟩ := Band.sector X a (First.off s hp) hu hd hf hl hr
    (preserved s hp X he)
  refine ⟨c,hc,Carrier.oddPrice G a (First.off s hp) X.m.Q X.m.S K R,?_,?_⟩
  · have hb : 1 ≤ Carrier.estimateCost a (First.off s hp) X.m.S K R := le_max_left ..
    unfold Carrier.oddPrice First.overhead
    refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le one_le_two hb) ?_
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  filter_upwards [hw] with n hn
  filter_upwards [hn,Channel.near X n] with v hv hv'
  obtain ⟨L,⟨w⟩⟩ := hv
  exact oddAt X s hp a hf w hd hΔ hg hγ hv'.2

end Measured

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
