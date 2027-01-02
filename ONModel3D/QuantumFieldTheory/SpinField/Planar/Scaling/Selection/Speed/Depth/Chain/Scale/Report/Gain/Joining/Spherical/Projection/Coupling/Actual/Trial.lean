module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Low
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Measurement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose the low physical table from the period and spectral gap of the given trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Actual

open Filter Network Network.Flow Critical NonGaussian Stress MeasureTheory
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector)
open Equator.Law (dimension)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Ladder (tri width_tri)
open Chain.Scale.Cap.Physical (Layout CutWidths)
open Chain.Lookup.Symmetry.Interval.Leg (MeasuredTrial)
open scoped Topology Classical

set_option maxHeartbeats 4200000
set_option maxRecDepth 7168
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 220000

variable {ν : Collision.State} {S : LatticeFamily} {ψ : RealTest} {Q : FieldLaw 2}
    {κ ι : Type} [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : ψ ≠ 0}
    {hQ : Q ∈ clusterLaws ν S ψ} {hw : Equator.Rigid.Measured ν S ψ}
    [FiniteDimensional ℝ (low Q (dimension ψ Q) 44)]
    {E : OrthonormalBasis κ ℝ (low Q (dimension ψ Q) 44)}
    {q₀ : OrthonormalBasis ι ℝ (sector (Spectrum.measured hν hS hp hw hQ).system
      (Spectrum.measured hν hS hp hw hQ).orthogonal 44)}
    {L : Chain.Scale.Cap.Physical.Layout hν S ψ (Spectrum.measured hν hS hp hw hQ) E q₀}
    {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] {k : ℕ} {σ : ℝ}
    {ω : Chain.Scale.Cap.Physical.CutWidths L.a σ} {θ₁ : Wide} {hθ : θ₁.val ≤ 1/10}
    [FiniteDimensional ℝ (low Q (dimension ψ Q) 3)]
    (x : Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k)

local notation "Δ₀" => dimension ψ Q
local notation "sp₀" => Spectrum.measured hν hS hp hw hQ
local notation "β₀" => width (tri (L.a*k))
local notation "U₀" => (32 * (L.A * ((width (tri (L.a*k))):ℝ)))

omit [Nonempty κ] in
theorem trial {u w : ℝ} (hu : 1/3 ≤ u) (hu' : u < 1/2) (hw₀ : 0 < w) (hw₁ : w < u) :
    let a := Mobius.Table.unit/4
    let b := Mobius.Table.unit/2
    ∃ d > (3:ℝ), ∃ P : ℝ, d < P ∧ Supply.Gap σ Q Δ₀ d ∧
    ∃ (_ : FiniteDimensional ℝ (low Q Δ₀ P)) (n l : ℕ)
      (e : OrthonormalBasis (Fin n) ℝ (low Q Δ₀ P))
      (q : OrthonormalBasis (Fin l) ℝ (sector (sp₀).system (sp₀).orthogonal P))
      (c : Fin n → Label a b →₀ ℝ), ∀ᶠ j : ℕ in atTop, 12 ≤ j ∧
      ∃ (v : Fin n → Mobius.Table.Outside →₀ ℝ)
        (t : Grade.Template sp₀ e q x.s.setup.orthonormalBasis a b L.A β₀ j c v
          ((((β₀:ℕ):ℝ)^j)^d / (((β₀:ℕ):ℝ)^j)^3)),
      t.frame.protect ≤ U₀ ∧ Fit {t.frame with protect := U₀} ∧
      2*(16*(t.frame.protect*t.frame.period)) ≤ U₀ ∧ t.PointRows ∧ t.spacious ∧
      ∀ C₀ : ℝ, ∃ (X : Supply (Fin n) Q Δ₀ 3 d u θ₁),
        Nonempty (Transport t.result.valid t.result.bound t.gain X) ∧
        C₀ ≤ X.F.cost ∧ X.F.period = (3:ℝ)^(L.a*k) ∧
        ∃ kit : Atlas.Column.Kit X.F u Δ₀ θ₁, kit.σ = σ ∧ kit.q = w ∧
          Nonempty (Atlas.Column.Selected X kit) := by
  intro a b
  have hβ : 1 < β₀ := by
    rw [x.width_eq]
    exact one_lt_pow₀ (one_lt_pow₀ (by decide) L.depth.ne') x.index.ne'
  have hβ' : 1 < ((β₀:ℕ):ℝ) := by exact_mod_cast hβ
  have hU : L.A ≤ U₀ := by
    have ha : 0 ≤ L.A := (by norm_num : (0:ℝ) ≤ 4096).trans L.protect
    linarith only [le_mul_of_one_le_right ha hβ'.le,ha]
  obtain ⟨d,hd,P,hP,hg,hfin,n,l,e,q,c,hj⟩ := low_table sp₀ x.s.setup.orthonormalBasis hν hS hp hw hQ
    L.protect hU hβ hu hu' hw₀ hw₁ hθ x.positive x.gap x.band x.cost
  refine ⟨d,hd,P,hP,hg,hfin,n,l,e,q,c,?_⟩
  filter_upwards [hj] with j hj
  obtain ⟨hl,v,t,hF,hp',ht,hc⟩ := hj
  refine ⟨hl,v,t,?_,hF,?_,hp',ht,fun C₀ => ?_⟩
  · rw [t.protect]; exact hU
  · rw [t.protect,t.period]; linarith
  obtain ⟨X,⟨J⟩,hcost,hk⟩ := hc C₀
  refine ⟨X,⟨J⟩,(le_max_left ..).trans_eq hcost.symm,?_,hk⟩
  rw [J.period,t.period,width_tri,Nat.cast_pow,Nat.cast_ofNat]

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
