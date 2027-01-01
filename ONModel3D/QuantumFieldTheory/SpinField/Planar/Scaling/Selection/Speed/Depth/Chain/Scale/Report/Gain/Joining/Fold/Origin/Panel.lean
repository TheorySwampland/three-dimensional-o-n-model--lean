module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Direction.Basis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Fixed

/-! The same physical series supplies the conditional mean on each fixed panel, in each detector direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin

open Filter Finset Reference Critical NonGaussian
open Letter.Packet.Field (Model)
open Chain.Scale.Cap.Physical (Stationary Modes)
open Chain.Scale.Report.Gain.Carrier.Contact (Follows Words model_positive follows_word)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Reading (positive Hilbert)
open Actual
open scoped Classical Topology RealInnerProductSpace

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {ν : Collision.State} {L : LatticeFamily} {p : RealTest}
    (z : Stationary v) (hν : IsFreeBoundaryState betaChi ν)
    (hL : IsRawField L) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν L p)
    {g : Filter ℕ} {w : ℕ → ℝ} {Z : ℕ → Letters A} {κ : ℝ} {hκ : 0 < κ}
    {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S : ℕ → ℕ} {χ : ∀ s, ℕ → Modes v → Reverse.Row A (S s)}
    (P : Potential.Profile v g w Z z.coordinates.detector hκ r f S χ)

local notation "B" => z.setup.orthonormalBasis

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

include hν hL hp hQ

theorem field {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ g) (y : Fin z.rank → ℝ) :
    Follows U (fun s => P.q s (P.R s)) v.q
      (fun s => P.Y s ((B).toBasis.equivFunL.symm y) 0 (P.R s)) (z.setup.potential y).val := by
  let _ := P.W.finite
  let a : Cylinder.Data v z.coordinates.detector ((B).toBasis.equivFunL.symm y) U :=
    ⟨P.R,S,P.W.N,κ,P.q,fun s => P.Y s ((B).toBasis.equivFunL.symm y),
      fun s => P.F s ((B).toBasis.equivFunL.symm y),hκ,P.lower,P.homogeneous,P.W.sites,
      P.geometry.floor,P.geometry.hr.mono_left hU,P.geometry.hs.mono_left hU,
      fun j T x => (Jet.words P.geometry P.W.matching.words j T x).mono_left hU,
      P.series.axis hU _⟩
  have he (j : ℤ) : ∀ᶠ s in U, Update.Ring.Step P.ν v.interior (a.base j s) (a.next j s) P.δ := by
    filter_upwards [P.steps.filter_mono hU,
      (Cylinder.inside P.geometry.hr j).filter_mono hU] with s hs hi
    exact hs _ hi.room
  have hh : Follows U (fun s => P.q s (Cylinder.index P.R 0 s)) v.q
      (fun s => P.Y s ((B).toBasis.equivFunL.symm y) 0 (Cylinder.index P.R 0 s))
      (z.setup.potential y).val := cylinder z hν hL hp hQ a P.physical he 0
  rwa [show Cylinder.index P.R 0 = P.R from funext (Cylinder.index_zero P.R)] at hh

theorem panel (y : Modes v) (N : ℕ) (x : Recovery.Letter.Word A N) :
    Tendsto (fun s => Potential.Center.observe (positive (P.lower s (P.R s)) hκ) N
        (P.Y s y 0 (P.R s)) x) g
      (𝓝 (Potential.Center.observe (model_positive v) N (z.setup.potential ((B).toBasis.equivFunL y)).val x)) := by
  refine (tendsto_iff_ultrafilter _ _ _).mpr fun U hU => ?_
  have h := field z hν hL hp hQ P hU ((B).toBasis.equivFunL y)
  rw [(B).toBasis.equivFunL.symm_apply_apply] at h
  have hw : Words U (fun s => P.q s (P.R s)) v.q := by
    intro T b
    let _ := P.W.finite
    have hh := (Jet.words P.geometry P.W.matching.words 0 T b).mono_left hU
    rwa [show Cylinder.index P.R 0 = P.R from funext (Cylinder.index_zero P.R)] at hh
  exact ((hw (box N) x).inv₀ (model_positive v _ _).ne').mul
    ((follows_word (box N) x).inner hw h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin
end
