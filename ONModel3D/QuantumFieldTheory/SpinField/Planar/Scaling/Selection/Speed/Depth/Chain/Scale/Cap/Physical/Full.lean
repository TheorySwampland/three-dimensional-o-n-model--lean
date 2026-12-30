module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Returns
import Mathlib.Tactic.Linarith

/-! The physical period and the corrected magnetic expansion force
a unique limit along all mesh sizes for the prescribed probe. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical NonGaussian Filter MeasureTheory Module Reference Letter Selection.Residue
open Letter.Packet.Field
open Annulus.Symmetry (fixedEigen fixedEigen_finite)
open Period (StationaryCoordinates)
open UniqueCFT.Rigidity.Arc (Dependent scalar complexSeries)
open Selection.Path Network
open scoped Topology

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A} (s : Low.Setup v r)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {H : ℝ → ℝ} {s₀ ℓ β : ℝ}


open Network.Flow (Wide Frame Tuning)
open Network.Flow.Frame.Solvable (Variables)

variable {κ ι : Type} [Fintype κ] [Nonempty κ] [Fintype ι] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {N : Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    {B : F.Solvable ι N r o V} (data : B.PeriodData)
    {Z : (Modes v) → Table.Map F.Tone} {z : ℕ → Table.Map F.Tone} {ρ : ℕ → (Modes v) →L[ℝ] (Fin r → ℝ)} {d : ℕ → (Modes v)}
    {O : Terminal.Observation (Fin r) (Fin r × List (Fin r))}
    {u : Wide} {γ δ : ℝ}

variable {z₀ : ℕ → Table.Map F.Tone}
open Radial.Magnetic.Word

theorem singleton (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Equator.Rigid.Measured ν S p) (hQ : Q ∈ clusterLaws ν S p)
    (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Envelope H ℓ)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (ho : Selection.Scale.OneLoss O)
    (ht : ∀ n, Nonempty (Period.Test a.drift O a.experiment.zero (Period.Metric.setupGram s) n))
    (hu : u.val < γ) (hδ : 0 < δ) (hb : γ+2*δ ≤ 1)
    (hZ : AnalyticAt ℝ Z 0) (hz : Z 0 = F.slice o u.width)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {D : Table.Map F.Tone →L[ℝ] Y} {J : (Fin r → ℝ) ≃L[ℝ] Y}
    (hD : D.comp (B.flow u.val γ (F.slice o u.width)) = J.toContinuousLinearMap)
    (hd : ∃ b : ℕ → Modes v, Tendsto b atTop (𝓝 0) ∧ b =ᶠ[Depth.visit ν S p Q s₀ ℓ] d)
    (h₀ : Identify.Reads hν F u.val (mesh s₀ ℓ) z₀)
    (g : Returns s a data u γ Z ν S p H β s₀ ℓ z₀ z ρ d) :
    HasFieldLimit atBot (law ν S (probeUnit ν S p)) Q ∧ clusterLaws ν S p = {Q} := by
  have hi := g.identifies hZ hd hS hp hw hQ hℓ ho ht h₀
  rw [hz] at hi
  refine frame s a B hν hS hp hQ hℓ hβ hH hv ho ht hu hδ hb hZ hz
    hD hi hd (ρ := ρ) ?_
  exact g.observed hZ hd hν hS hp hℓ hβ hH hδ
    (hu.le.trans (le_add_of_nonneg_right hδ.le)) hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
