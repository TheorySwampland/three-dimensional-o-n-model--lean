module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Mixed.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Similar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Limit

import Mathlib.Tactic.Linarith

/-! A common magnetic normalization and a formal reading, including scaling for every separated quotient and the physical residue. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions columnLabel output outputKernel kernel batch)
open Product (indices groupedSeries joint)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

variable {q : ℕ} {T : ℝ}

open Network.Flow (Family Item Plain join leaf)
open Network.Flow.Mark (Space Leg)
open Speed.Depth.Radial.Magnetic.Word


open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)
open Letter.Period.Separated (project residue_project)
open Letter.Packet.Field.Low (Outer Inner)
open Axis.Mixed (unitPair unitPair_injective)
open Spin (Seed label Prepared)
open NonGaussian (betaChi)
open Equator.Rigid (normalizedKernel)
open Stress.Fusion.Odd (Full)

structure Fields (α : ℝ) where
  spectrum : Spectrum s 3
  seed : Seed v
  ratio : R
  prepared : Prepared a spectrum seed ratio α
  pair : R
  one : constantCoeff pair = 1
  reference : ∀ n, a.eval n pair = kernel a n (label spectrum seed ∘ fun _ : Fin 2 => 0)
    (region unitPair)
  positive : 0 < Δ
  joint : Plane.Vertex.Joint Q
  scales : ∀ n, scaling (J := Letter.Period.Separated.Quotient a.drift n) a n
    (Letter.Period.Separated.project a.drift n) (label spectrum seed)
    (a.eval n ∘ Power.character ratio b)
  form : Space R →ₗ[R] R
  lift : Lift a (label spectrum seed) (Power.character ratio b) (Power.inverseRoot pair) form

variable {ν : Collision.State} {S₀ : LatticeFamily} {g : RealTest} {α : ℝ}

theorem fields (p : Seed v) (w : Letter.Period.Neutral s) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S₀) (hf : g ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ g)
    (he : Outer v) (hi : Inner v) (ha : Available s) (hΔ : 0 < Δ) (hd : Δ < 1)
    (hfull : Full (normalizedKernel Q) Δ) (hg : Band.cut Q Δ α ≤ Band.cut Q Δ Δ)
    (hl : Δ ≤ α) (hu : α ≤ 3) : ∃ u : Fields a α, u.seed = p := by
  obtain ⟨V⟩ := ha.2 3 le_rfl
  obtain ⟨t,ht⟩ := Spin.prepare a V p ha hfull hg hl hu
  obtain ⟨z,hz⟩ := kernel_series a ha (label V p ∘ fun _ => 0) unitPair_injective
  have hj := Plane.Vertex.joint v.system hν hS hf hQ
  have hone := Axis.Mixed.unit_residue ht 0 hj hΔ.le
  rw [← hz,Pair.residue_eval] at hone
  obtain ⟨L,hL⟩ := exists_lift a (label V p) (Power.character t b) (Power.inverseRoot z) ha
  exact ⟨⟨V,p,t,ht,z,hone,hz,hΔ,hj,
    fun n => Axis.Mixed.scaling ht n w he hi hΔ.le hd hν hS hf hQ,L,hL⟩,rfl⟩

theorem physical_fields (p : Seed v) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S₀) (hf : g ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ g)
    (hw : Equator.Rigid.Measured ν S₀ g) {σ : ℝ} (hσ : 0 < σ)
    (hs : Δ + 4*σ < 3/2) (hg : Band.cut Q Δ (Δ+4*σ) = Band.cut Q Δ Δ)
    (hΔ : Δ = Equator.Law.dimension g Q)
    (w : Letter.Period.Neutral s) (he : Outer v) (hi : Inner v) (ha : Available s) :
    ∃ u : Fields a (Δ+2*σ), u.seed = p := by
  subst Δ
  obtain ⟨hl,hu,hfull⟩ := Speed.Depth.Radial.Magnetic.Spin.measured hν hS hf hw hQ
  refine fields a p w hν hS hf hQ he hi ha (by linarith only [hl]) (by linarith only [hu])
    hfull ?_ (by linarith only [hσ]) (by linarith only [hσ,hs])
  exact le_trans (Stress.Insertion.Radial.band_mono (by linarith only [hσ])) hg.le

variable {a} (u : Fields a α) {J : Type} [CommRing J] [Algebra ℝ J]
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] J)

namespace Fields

def charge (x : ℝ) := a.eval M (Power.character u.ratio b x)

def norm := a.eval M (Power.inverseRoot u.pair)

def read := functional a M φ (label u.spectrum u.seed) (u.charge M) (φ (u.norm M))

def Scales := scaling a M φ (label u.spectrum u.seed) (u.charge M)

theorem projected : u.Scales (J := Letter.Period.Separated.Quotient a.drift M) M
    (Letter.Period.Separated.project a.drift M) := u.scales M

theorem ordinary : u.Scales M (residue a.drift M a.experiment.zero) := by
  intro q l x hx d
  have h := congrArg (Letter.Period.Separated.residue a.experiment.zero) (u.scales M q l x hx d)
  rw [map_mul,map_pow,residue_project,residue_project,residue_project] at h
  exact h

theorem physical : Network.Flow.Mark.Agrees (u.read M (residue a.drift M a.experiment.zero))
    (normalizedKernel Q) Δ :=
  agrees M u.prepared u.joint u.positive.le u.one

end Fields

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free
end
