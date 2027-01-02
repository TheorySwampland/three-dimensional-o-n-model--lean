module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Stride
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The two signs use one pressure constant and the same budget.
Both exponential tails are paid before any moving sample is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Chamber

open Filter
open scoped Topology Classical
open Network Network.Flow
open Calibration.High (Supply)
open Network.Eliminate (low)
open Network.Flow.Slot (Mass dimension)
open QFTInfra.Foundation (Point)
open Tower Channel
open Footprint Registration
open Mark.Orbit (push)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Atlas (Cell)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u θ : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)] [FiniteDimensional ℝ (low Q Δ Δ)]
    (X : Supply κ Q Δ p d u η)
    (sp : Spectrum Q Δ) (hp : 0 ≤ p)
    {F : Frame κ} {M : Model F} {μ₀ : ℝ}
    {kit : Atlas.Column.Kit X.F u Δ η} {f : Atlas.Column.Selected X kit}
    (j : SeedPair M sp f μ₀) (ev : Coordinate.Even X)
    {n m b : ℕ} {R K H D c C k e σ : ℝ} {v : Table.Map X.F.Tone}

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "B" => X.F.ratio.val
local notation "Z" => Table.Map X.F.Tone
local notation "d₀" => Coordinate.graph X sp ev
local notation "a₀" => Channel.center X sp ev
local notation "o₀" => Channel.full X sp ev
local notation "a₁" => Channel.minus X sp ev
local notation "f₀" => Measured.positive X sp hp a₀ o₀ j
local notation "f₁" => Measured.magnetic X sp hp a₁ j
local notation "h₊" => (show (1:ℝ)^2 = 1 by norm_num)
local notation "h₋" => (show (-1:ℝ)^2 = 1 by norm_num)

variable {μ : ℝ} (g : Arm.Geometry M μ) (he : μ = 4*M.radius)
    (t : Critical.Spacing) (cost : ℝ)

local notation "S" => Coupling.sectionMap X sp
local notation "H₁" => reserve X sp hp j ev
local notation "k₁" => (1+H₁)

theorem both (hs : ∀ x : E, X.m.Q (push Mark.negative x) = Coordinate.spin sp p (X.m.Q x))
    (hd : 3 < d) (hu : p ≤ 3) (hΔ : Δ ≤ p)
    (hg : Supply.Gap θ Q Δ d) (hγ : Δ + 4*θ ≤ d) (hμ : 24 ≤ μ)
    (hσ : 0 < σ ∧ 6*σ ≤ d-3 ∧ 6*σ ≤ (3+4*θ)-3)
    {w : ℕ} (hw : X.F.period = (3:ℝ)^w) (hr : F.ratio.val = X.F.ratio.val) :
    let N := (3:ℕ)^(w*X.F.long)
    ∃ C : ℝ, ∀ D δ p₀ : ℝ, M.exponent + max d (3+4*θ) ≤ p₀ →
      ∃ r : Cost k₁, ∀ᶠ m : ℕ in atTop,
        Stride r (N^(m+1)) M.exponent p₀ D δ μ σ d ∧
        Stride r (N^(m+1)) M.exponent p₀ D δ μ σ (3+4*θ) ∧
        ∀ e > (0:ℝ), ∀ᶠ v in 𝓝 X.base,
          Prepared X sp hp j ev g he t cost r θ C (N^(m+1)) m v e := by
  intro N
  obtain ⟨C,hC⟩ := prepare X sp hp j ev g he t cost hs hd hu hΔ hg hγ hw hr
  refine ⟨C,fun D δ p₀ hp₀ => ?_⟩
  have hN : 1 < N := (Precision.Seed.Bare.Rooted.odd_ratio hw X.large).1
  have h₀ : M.exponent+d ≤ p₀ := (add_le_add le_rfl (le_max_left ..)).trans hp₀
  have h₁ : M.exponent+(3+4*θ) ≤ p₀ := (add_le_add le_rfl (le_max_right ..)).trans hp₀
  have hk : 0 ≤ k₁ := add_nonneg zero_le_one
    (le_trans (by positivity) (even_room X sp hp j ev))
  obtain ⟨r,hD,hK,h⟩ := hC (2*D*Real.exp δ) σ hσ.1
  refine ⟨r,?_⟩
  filter_upwards [h,stride hN h₀ hD hK hk hμ hσ.1 hσ.2.1,
    stride hN h₁ hD hK hk hμ hσ.1 hσ.2.2] with m hm he₀ he₁
  exact ⟨he₀ hm.1,he₁ hm.1,hm.2⟩

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
