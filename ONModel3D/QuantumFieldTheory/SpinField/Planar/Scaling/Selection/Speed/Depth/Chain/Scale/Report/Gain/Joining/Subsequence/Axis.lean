module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Subsequence.Renew
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Subsequence.Germ
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Returns

/-! It suffices to run the physical renewal once on the visiting
filter. Each requested subsequence inherits the same expression
for the corrected table and measured column, even when another
finite analytic presentation of the ideal is used. -/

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
    {B : F.Solvable ι N r o V} (data : B.PeriodData)
    {Z : (Modes v) → Table.Map F.Tone} {z : ℕ → Table.Map F.Tone} {ρ : ℕ → (Modes v) →L[ℝ] (Fin r → ℝ)} {d : ℕ → (Modes v)}
    {O : Terminal.Observation (Fin r) (Fin r × List (Fin r))}
    {u : Wide} {γ δ : ℝ}

variable {z₀ : ℕ → Table.Map F.Tone}
open Radial.Magnetic.Word

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem Returns.of_axis (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hℓ : 0 < ℓ) {k : ℕ} {g : Fin k → (Fin r → ℝ) → ℝ}
    (hg : ∀ i, AnalyticAt ℝ (g i) 0)
    (hi : Letter.Stationary.Generates (fun i => complexSeries (Fin r) (a.drift i)) g)
    (ha :
      let _ := fixedEigen_finite v.system v.orthogonal 3
      let f := fun i => complexSeries (Fin r) (a.drift i)
      Nonempty (Renewal data u γ s.orthonormalBasis.toBasis f
        (fun x i => g i (s.orthonormalBasis.toBasis.equivFunL x)) a.detector.read v.K.push Z
        (Depth.visit ν S p Q s₀ ℓ) (Radial.Measured.cost d (cost H β s₀ ℓ) 1) z₀ z ρ d)) :
    Returns s a data u γ Z ν S p H β s₀ ℓ z₀ z ρ d := by
  have := fixedEigen_finite v.system v.orthogonal 3
  obtain ⟨q⟩ := ha
  intro k' g' hg' hi' σ hσ hμ
  have hv : map σ atTop ≤ Depth.visit ν S p Q s₀ ℓ :=
    (tendsto_probe_visit_iff hν hS hp (vanishing_mesh s₀ hℓ)).mpr ⟨hσ,hμ⟩
  have hk : Letter.Stationary.Generates (fun i => complexSeries (Fin r) (a.drift i)) g' := hi'
  refine ⟨q.subsequence inf_le_left hv ?_
    (hk.local_zero s.orthonormalBasis.toBasis a.experiment.drift_zero hg' hi hg)⟩
  funext i
  rw [map_zero]
  exact hi.zero a.experiment.drift_zero i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
