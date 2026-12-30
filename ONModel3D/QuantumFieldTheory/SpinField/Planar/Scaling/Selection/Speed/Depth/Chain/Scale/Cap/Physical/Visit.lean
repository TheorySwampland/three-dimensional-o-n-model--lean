module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Period
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Presentation

/-! Selection on the actual fixed eigenspace of the magnetic packet.
Each visit reads the same detector and the same period matrix. -/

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

abbrev Modes (v : Model Q Δ m A) := ↥(fixedEigen v.system v.orthogonal 3)

variable {Ω Y : Type} [MeasurableSpace Ω] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {z : ℕ → Table.Map Ω} {ρ : ℕ → (Modes v) →L[ℝ] (Fin r → ℝ)} {d : ℕ → (Modes v)}

variable {R : ReferenceData (Modes v) (Fin r → ℝ) (Table.Map Ω) (Table.Map Ω) (fun _ => (Table.Map Ω))} {M : (Table.Map Ω) → (Fin r → ℝ) →L[ℝ] (Table.Map Ω)}
    {e : Chart.Equation (R.Z 0) (Fin r → ℝ) Y Y}
    {I : Move.Insertion (Measure.count : Measure ℕ) (R.Z 0) R.L e.period M 0}

/-- The observed tables and coordinate derivatives are fixed across visits.
Only the coefficient expansions may depend on the visiting sequence. -/
def Reads (e : Chart.Equation (R.Z 0) (Fin r → ℝ) Y Y)
    (I : Move.Insertion (Measure.count : Measure ℕ) (R.Z 0) R.L e.period M 0)
    (ν : Collision.State) (S : LatticeFamily) (p : RealTest) (H : ℝ → ℝ)
    (β s₀ ℓ : ℝ) (z : ℕ → (Table.Map Ω)) (ρ : ℕ → (Modes v) →L[ℝ] (Fin r → ℝ)) (d : ℕ → (Modes v)) : Prop :=
  have : FiniteDimensional ℝ (Modes v) := fixedEigen_finite v.system v.orthogonal 3
  let F := fun i => complexSeries (Fin r) (a.drift i)
  ∀ k (g : Fin k → (Fin r → ℝ) → ℝ), (∀ i, AnalyticAt ℝ (g i) 0) →
    (∀ u, u ∈ Ideal.span (Set.range fun i => scalar (g i)) ↔ Dependent F u) →
    ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
    HasFieldLimit atTop (fun j => law ν S (probeUnit ν S p) (Speed.mesh s₀ ℓ (σ j))) Q →
    Nonempty (Radial.Reading (S := R) e I s.orthonormalBasis.toBasis F
      (fun x i => g i (s.orthonormalBasis.toBasis.equivFunL x)) a.detector.read v.K.push
      (map σ atTop) (Radial.Measured.cost d (cost H β s₀ ℓ) 1) z ρ d)

variable {O : Terminal.Observation (Fin r) (Fin r × List (Fin r))}

theorem select (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Envelope H ℓ)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (ho : Selection.Scale.OneLoss O)
    (ht : ∀ n, Nonempty (Period.Test a.drift O a.experiment.zero (Period.Metric.setupGram s) n))
    (hZ : AnalyticAt ℝ R.Z 0) (hM : AnalyticAt ℝ M (R.Z 0))
    {J : (Fin r → ℝ) ≃L[ℝ] (Fin r → ℝ)} (hJ : R.P.comp (M (R.Z 0)) = J.toContinuousLinearMap)
    {op : Operator (Fin r → ℝ) (fun _ => (Table.Map Ω))} (hop : ∃ C, op.Bounds C)
    (hcomp : ∀ᶠ x in 𝓝 (R.Z 0), (Layer.calibrated R J M e.period).Compatible op x)
    (hident : Identifies ν S p Q s₀ ℓ z (R.Z 0))
    (hlocal : ∃ u : ℕ → (Modes v), Tendsto u atTop (𝓝 0) ∧ u =ᶠ[Depth.visit ν S p Q s₀ ℓ] d)
    (hread : Reads s a (R := R) e I ν S p H β s₀ ℓ z ρ d) :
    HasFieldLimit atBot (law ν S (probeUnit ν S p)) Q ∧ clusterLaws ν S p = {Q} := by
  have : FiniteDimensional ℝ (Modes v) := fixedEigen_finite v.system v.orthogonal 3
  have he : finrank ℝ (Modes v) = finrank ℝ (Fin r → ℝ) := by
    rw [s.finrank_eq,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  exact select_of_period (ρ := ρ) (G := innerSL ℝ) (R := R) (e := e) (I := I)
    hν hS hp hQ hℓ hβ hH hv hZ he hM analyticAt_const hJ hop hcomp hident hlocal
    a.experiment a.offset a.detected ho ht (fun _ hu => real_inner_self_pos.mpr hu) hread

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
