module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Measured.Even
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Measured.Reduced
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Measured.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Measured.Floor
import Mathlib.Tactic.Positivity

/-! A common choice of prices supplies the two ordinary
courses and their comparisons with every measured column.
The measured laws are required only for the edge being used. -/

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

open Footprint
open Registration

variable {F : Frame κ} {M : Model F} {μ₀ : ℝ}
    {t : Atlas.Column.Kit X.F u Δ η} {f : Atlas.Column.Selected X t}
    (j : SeedPair M s f μ₀)

local notation "Z" => Table.Map X.F.Tone

variable [FiniteDimensional ℝ (low Q Δ Δ)]
    {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    (a' : Projection.Section (Mass X.F u) V') {k e H D σ δ : ℝ}

structure Admission (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G]
    (r : Cost k) (θ R K H : ℝ) (b n : ℕ) (v : Z) (e : ℝ) : Prop where
  steps : (b:ℝ) = B^n
  ordinary : ∃ t > (0:ℝ), ∃ P ≥ (1:ℝ), r.c ≤ t ∧
    Cover (positive X s hp a o j) b n v d r.c r.C r.K e H P ∧
    Even X s hp a o G R K t P n v
  first : ∃ t > (0:ℝ), ∃ P ≥ (1:ℝ), r.c ≤ t ∧
    Cover (magnetic X s hp a' j) b n v (3+4*θ) r.c r.C r.K e H P ∧
    Odd X s hp a' G θ R K t P n v

theorem simultaneous (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G]
    (R K H k D : ℝ) (hd : 3 < d) (hu : p ≤ 3) (hΔ : Δ ≤ p)
    (hg : Supply.Gap θ Q Δ d) (hγ : Δ + 4*θ ≤ d) (hσ : 0 < σ)
    (g : Gate a o) (hf : a.Fits (evenBand s hp) X.m.Q) (hf' : a'.Fits (First.off s hp) X.m.Q)
    {N : ℕ} (hn : (N:ℝ) = B) (hN : 1 < N) :
    ∃ r : Cost k, D ≤ r.D ∧ 4*r.C ≤ r.K ∧ ∀ᶠ n : ℕ in atTop,
      r.Good (N^n) σ ∧ ∀ e > (0:ℝ), ∀ᶠ v in 𝓝 X.base,
        Admission X s hp a o j a' G r θ R K H (N^n) n v e := by
  obtain ⟨t,ht,P,hP,h⟩ := even X s hp a o G R K hd hu g hf
  obtain ⟨t',ht',P',hP',h'⟩ := odd X s hp a' G R K hd hu hΔ hg hγ hf'
  obtain ⟨r,hr,hk,hc,hb⟩ := budget
    (positive_printed X s hp a o j hd hu hn g hf)
    (magnetic_printed X s hp a' j hd hu hΔ hg hγ hn hf')
    hN hσ (lt_min ht ht') k D H P P'
  refine ⟨r,hr,hk,?_⟩
  filter_upwards [h,h',hb] with n hn₁ hn₂ hn₃
  refine ⟨hn₃.1,fun e he => ?_⟩
  filter_upwards [hn₁,hn₂,hn₃.2 e he] with v hv₁ hv₂ hv₃
  exact ⟨by rw [Nat.cast_pow,hn],⟨t,ht,P,hP,hc.trans (min_le_left ..),hv₃.1,hv₁⟩,
    t',ht',P',hP',hc.trans (min_le_right ..),hv₃.2,hv₂⟩

end Measured

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
