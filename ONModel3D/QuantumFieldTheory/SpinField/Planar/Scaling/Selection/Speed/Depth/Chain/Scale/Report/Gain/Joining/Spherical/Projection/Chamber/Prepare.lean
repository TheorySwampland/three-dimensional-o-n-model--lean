module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Visible
import Mathlib.Tactic.Positivity

/-! Choose the pressure price before the stride and the signed
projection budget after that price. All actual singleton and initial column
estimates then hold at one and the same moving table. -/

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
local notation "width" => (‖j.sample Δ‖+1)
local notation "radial" => charge X sp ev M

def reserve := width * (2 * max ‖(f₀).q‖ ‖(f₁).q‖)

omit [FiniteDimensional ℝ (low Q Δ Δ)] in
theorem even_room : width * (2*‖(f₀).q‖) ≤ reserve X sp hp j ev :=
  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_left ..) two_pos.le) (by positivity)

omit [FiniteDimensional ℝ (low Q Δ Δ)] in
theorem odd_room : width * (2*‖(f₁).q‖) ≤ reserve X sp hp j ev :=
  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_right ..) two_pos.le) (by positivity)

local notation "H₁" => reserve X sp hp j ev
local notation "k₁" => (1+H₁)

structure Prepared (r : Cost k₁) (θ C : ℝ) (b m : ℕ) (v : Z) (e : ℝ) : Prop where
  window : Patch.Prepared X M μ cost t m v C
  small : dimension X.o η v ∈ Set.Icc (0:ℝ) 2
  microscopic : Coupling.Visible j g he (dimension X.o η v)
  dual : Allowance X sp hp j ev r θ (charge X sp ev M)
    (Coupling.coefficient X S M μ cost t C) H₁ b (m+1) v e

theorem prepare (hs : ∀ x : E, X.m.Q (push Mark.negative x) = Coordinate.spin sp p (X.m.Q x))
    (hd : 3 < d) (hu : p ≤ 3) (hΔ : Δ ≤ p)
    (hg : Supply.Gap θ Q Δ d) (hγ : Δ + 4*θ ≤ d)
    {w : ℕ} (hw : X.F.period = (3:ℝ)^w) (hr : F.ratio.val = X.F.ratio.val) :
    let N := (3:ℕ)^(w*X.F.long)
    ∃ C : ℝ, ∀ D : ℝ, ∀ σ > (0:ℝ), ∃ r : Cost k₁, D ≤ r.D ∧ 4*r.C ≤ r.K ∧
      ∀ᶠ m : ℕ in atTop, r.Good (N^(m+1)) σ ∧ ∀ e > (0:ℝ), ∀ᶠ v in 𝓝 X.base,
        Prepared X sp hp j ev g he t cost r θ C (N^(m+1)) m v e := by
  obtain ⟨C,hC⟩ := Patch.prepare X M μ cost t hr hu hd sp.positive (sp.small.trans one_lt_two)
  have ht := X.gauge.dimension_analytic.continuousAt.tendsto
  rw [X.gauge.height] at ht
  have he' := ht.eventually (Icc_mem_nhds sp.positive (sp.small.trans one_lt_two))
  have hn := (Precision.Seed.Bare.Rooted.ratio_three hw).symm
  refine ⟨C,fun D σ hσ => ?_⟩
  obtain ⟨r,hD,hK,h⟩ := allowance X sp hp j ev hs (charge X sp ev M)
    (Coupling.coefficient X S M μ cost t C) H₁ k₁ D hd hu hΔ hg hγ hσ hn
    (Precision.Seed.Bare.Rooted.odd_ratio hw X.large).1
  refine ⟨r,hD,hK,?_⟩
  filter_upwards [h] with m hm
  refine ⟨hm.1,fun e he₀ => ?_⟩
  filter_upwards [hC m,he',Coupling.visible j g he hs,hm.2 e he₀] with v h₀ h₁ h₂ h₃
  exact ⟨h₀,h₁,h₂,h₃⟩

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
