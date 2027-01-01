module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Measured.Physical

/-! Simultaneous band estimates with two different signed graph
spaces. The stride, the moving table and the covering budget are shared. -/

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

structure Allowance (r : Cost k) (θ R K H : ℝ) (b n : ℕ) (v : Z) (e : ℝ) : Prop where
  steps : (b:ℝ) = B^n
  proper : Measured.Proper X sp j v
  even : ∃ t > (0:ℝ), ∃ P ≥ (1:ℝ), r.c ≤ t ∧
    Measured.Cover f₀ b n v d r.c r.C r.K e H P ∧
    Measured.Even X sp hp a₀ o₀ (sheet 1) R K t P n v
  odd : ∃ t > (0:ℝ), ∃ P ≥ (1:ℝ), r.c ≤ t ∧
    Measured.Cover f₁ b n v (3+4*θ) r.c r.C r.K e H P ∧
    Measured.Odd X sp hp a₁ (sheet (-1)) θ R K t P n v

theorem allowance (hs : ∀ x : E, X.m.Q (push Mark.negative x) = Coordinate.spin sp p (X.m.Q x))
    (R K H k D : ℝ) (hd : 3 < d) (hu : p ≤ 3) (hΔ : Δ ≤ p)
    (hg : Supply.Gap θ Q Δ d) (hγ : Δ + 4*θ ≤ d) (hσ : 0 < σ)
    {N : ℕ} (hn : (N:ℝ) = B) (hN : 1 < N) :
    ∃ r : Cost k, D ≤ r.D ∧ 4*r.C ≤ r.K ∧ ∀ᶠ m : ℕ in atTop,
      r.Good (N^(m+1)) σ ∧ ∀ e > (0:ℝ), ∀ᶠ v in 𝓝 X.base,
        Allowance X sp hp j ev r θ R K H (N^(m+1)) (m+1) v e := by
  have g := Channel.gate X sp ev
  have hf := Channel.even_fit X sp hp ev hs
  have hf' := Channel.odd_fit X sp hp ev hs
  obtain ⟨t,ht,P,hP,h⟩ := Measured.even X sp hp a₀ o₀ (sheet 1) R K hd hu g hf
  obtain ⟨t',ht',P',hP',h'⟩ := Measured.odd X sp hp a₁ (sheet (-1)) R K hd hu hΔ hg hγ hf'
  obtain ⟨r,hr,hk,hc,hb⟩ := Measured.budget
    (Measured.positive_printed X sp hp a₀ o₀ j hd hu hn g hf)
    (Measured.magnetic_printed X sp hp a₁ j hd hu hΔ hg hγ hn hf')
    hN hσ (lt_min ht ht') k D H P P'
  refine ⟨r,hr,hk,?_⟩
  have hi := tendsto_add_atTop_nat 1
  filter_upwards [hi.eventually h,hi.eventually h',hi.eventually hb] with m ha hq hb'
  refine ⟨hb'.1,fun e he => ?_⟩
  filter_upwards [Measured.proper X sp j hs,ha,hq,hb'.2 e he] with v hv hu₁ hu₂ hv'
  exact ⟨by rw [Nat.cast_pow,hn],hv,⟨t,ht,P,hP,hc.trans (min_le_left ..),hv'.1,hu₁⟩,
    t',ht',P',hP',hc.trans (min_le_right ..),hv'.2,hu₂⟩

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
