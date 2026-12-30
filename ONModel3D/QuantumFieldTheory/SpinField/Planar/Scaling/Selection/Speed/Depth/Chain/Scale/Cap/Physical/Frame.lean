module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Visit
import Mathlib.Tactic.Linarith

/-! Use the physical response to choose coordinates after the width.
The sequence of magnetic tables identifies the law in these coordinates. -/

@[expose] public section
noncomputable section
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
    (B : F.Solvable ι N r o V)
    {Z : (Modes v) → Table.Map F.Tone} {z : ℕ → Table.Map F.Tone} {ρ : ℕ → (Modes v) →L[ℝ] (Fin r → ℝ)} {d : ℕ → (Modes v)}
    {O : Terminal.Observation (Fin r) (Fin r × List (Fin r))}
    {u : Wide} {γ δ : ℝ}

/-- What has to be read on the lattice when the period equations have
been pulled back to the width of the observed magnetic table. -/
def Observed (hδ : 0 < δ) (u b : Wide) (γ : ℝ) (Z : (Modes v) → Table.Map F.Tone)
    (ν : Collision.State) (S : LatticeFamily) (p : RealTest) (H : ℝ → ℝ)
    (β s₀ ℓ : ℝ) (z : ℕ → Table.Map F.Tone) (ρ : ℕ → (Modes v) →L[ℝ] (Fin r → ℝ)) (d : ℕ → (Modes v)) : Prop :=
  ∀ (w : Fin r → F.Tone)
    (e : Chart.Equation (Z 0) (Fin r → ℝ) (Variables ι r) (Variables ι r))
    (I : Move.Insertion (Measure.count : Measure ℕ) (Z 0)
      (F.widen u.val γ) e.period (B.flow u.val γ) 0),
    e.map = (B.equationAt b).map → e.base = (B.equationAt b).base →
    e.last = (B.equationAt b).last →
    (∀ x, e.rhs x = (B.equationAt b).rhs (F.widen u.val b.val x)) →
    (∀ᶠ x in 𝓝 (Z 0), I.full x = B.flow u.val γ x) →
    AnalyticAt ℝ (B.flow u.val γ) (Z 0) →
    Reads s a (R := Flow.spaces (β := u.val) (β' := γ) F.size F.size_nonneg
      F.measurable_tone hδ.le w Z) e I ν S p H β s₀ ℓ z ρ d

theorem frame (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Envelope H ℓ)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (ho : Selection.Scale.OneLoss O)
    (ht : ∀ n, Nonempty (Period.Test a.drift O a.experiment.zero (Period.Metric.setupGram s) n))
    (hu : u.val < γ) (hδ : 0 < δ) (hb : γ+2*δ ≤ 1)
    (hZ : AnalyticAt ℝ Z 0) (hz : Z 0 = F.slice o u.width)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {D : Table.Map F.Tone →L[ℝ] Y} {J₀ : (Fin r → ℝ) ≃L[ℝ] Y}
    (hD : D.comp (B.flow u.val γ (F.slice o u.width)) = J₀.toContinuousLinearMap)
    (hident : Identifies ν S p Q s₀ ℓ z (F.slice o u.width))
    (hlocal : ∃ b : ℕ → (Modes v), Tendsto b atTop (𝓝 0) ∧ b =ᶠ[Depth.visit ν S p Q s₀ ℓ] d)
    (hr : Observed s a B hδ u
      ⟨γ+δ,by constructor <;> linarith only [u.nonneg,hu,hδ,hb]⟩ γ Z ν S p H β s₀ ℓ z ρ d) :
    HasFieldLimit atBot (law ν S (probeUnit ν S p)) Q ∧ clusterLaws ν S p = {Q} := by
  obtain ⟨w,J,e,I,op,hJ,hmap,hbase,hlast,hrhs,hfull,ha,hbound,hcompat⟩ :=
    B.presentation hu hδ hb hz hD
  have hi : Identifies ν S p Q s₀ ℓ z (Z 0) := hz.symm ▸ hident
  exact select s a hν hS hp hQ hℓ hβ hH hv ho ht (R :=
    Flow.spaces (β := u.val) (β' := γ) F.size F.size_nonneg F.measurable_tone hδ.le w Z)
    hZ ha (J := J) hJ (op := op) hbound hcompat hi hlocal
    (hr w e I hmap hbase hlast hrhs hfull ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
