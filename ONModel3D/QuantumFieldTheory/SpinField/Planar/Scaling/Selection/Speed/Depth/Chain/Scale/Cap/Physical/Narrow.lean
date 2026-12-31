module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Full

/-! Pass from the narrower extension on the stationary coordinates
to the table measured on the actual energy-three space. -/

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

set_option maxHeartbeats 500000 in
theorem of_extension (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Equator.Rigid.Measured ν S p) (hQ : Q ∈ clusterLaws ν S p)
    (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Envelope H ℓ)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (ho : Selection.Scale.OneLoss O)
    (ht : ∀ n, Nonempty (Period.Test a.drift O a.experiment.zero (Period.Metric.setupGram s) n))
    {b : Wide} (hbu : b.val ≤ u.val) (hu : u.val < γ) (hδ : 0 < δ) (hb : γ+2*δ ≤ 1)
    {L : F.Tone → MvPowerSeries (Fin r) ℝ}
    (he : ∃ Y : (Fin r → ℝ) → Table.Map F.Tone, AnalyticAt ℝ Y 0 ∧ Y 0 = F.slice o b.width ∧
      ∀ t, complexSeries (Fin r) (L t) - scalar (fun x => Y x t) ∈
        forceIdeal (fun i => complexSeries (Fin r) (a.drift i)))
    (hi : Function.Injective (B.flow u.val γ (F.slice o u.width)))
    (hd : ∃ x : ℕ → Modes v, Tendsto x atTop (𝓝 0) ∧ x =ᶠ[Depth.visit ν S p Q s₀ ℓ] d)
    (h₀ : Identify.Reads hν F u.val (mesh s₀ ℓ) z₀)
    (hr : ∀ Y : (Fin r → ℝ) → Table.Map F.Tone, AnalyticAt ℝ Y 0 → Y 0 = F.slice o b.width →
      (∀ t, complexSeries (Fin r) (L t) - scalar (fun x => Y x t) ∈
        forceIdeal (fun i => complexSeries (Fin r) (a.drift i))) →
      ∃ z ρ, Returns s a data u γ (F.widen b.val u.val ∘ Y ∘ s.orthonormalBasis.toBasis.equivFunL)
        ν S p H β s₀ ℓ z₀ z ρ d) :
    HasFieldLimit atBot (law ν S (probeUnit ν S p)) Q ∧ clusterLaws ν S p = {Q} := by
  obtain ⟨Y,hY,h₁,hI⟩ := he
  obtain ⟨z,ρ,h⟩ := hr Y hY h₁ hI
  let Z := F.widen b.val u.val ∘ Y ∘ s.orthonormalBasis.toBasis.equivFunL
  have hZ : AnalyticAt ℝ Z 0 := ((F.widen b.val u.val).analyticAt _).comp
    (hY.comp_of_eq (s.orthonormalBasis.toBasis.equivFunL.toContinuousLinearMap.analyticAt _)
      (map_zero _))
  have hz : Z 0 = F.slice o u.width := by
    simp only [Z,Function.comp_apply,map_zero,h₁,F.slice_widen B.steady b u hbu]
  obtain ⟨w,J,hJ⟩ := Flow.select_entries _ hi
  exact singleton s a data hν hS hp hw hQ hℓ hβ hH hv ho ht hu hδ hb hZ hz hJ hd h₀ h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
