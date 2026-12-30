module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Observe

/-! Derive identification of the probe and the measured reading
from the same renewal on each visiting sequence. -/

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

def Returns (u : Wide) (γ : ℝ) (Z : Modes v → Table.Map F.Tone)
    (ν : Collision.State) (S : LatticeFamily) (p : RealTest) (H : ℝ → ℝ)
    (β s₀ ℓ : ℝ) (z₀ z : ℕ → Table.Map F.Tone)
    (ρ : ℕ → Modes v →L[ℝ] (Fin r → ℝ)) (d : ℕ → Modes v) : Prop :=
  have : FiniteDimensional ℝ (Modes v) := fixedEigen_finite v.system v.orthogonal 3
  let f := fun i => complexSeries (Fin r) (a.drift i)
  ∀ k (g : Fin k → (Fin r → ℝ) → ℝ), (∀ i, AnalyticAt ℝ (g i) 0) →
    (∀ x, x ∈ Ideal.span (Set.range fun i => scalar (g i)) ↔ Dependent f x) →
    ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
    HasFieldLimit atTop (fun j => law ν S (probeUnit ν S p) (Speed.mesh s₀ ℓ (σ j))) Q →
    Nonempty (Renewal data u γ s.orthonormalBasis.toBasis f
      (fun x i => g i (s.orthonormalBasis.toBasis.equivFunL x)) a.detector.read v.K.push Z
      (map σ atTop) (Radial.Measured.cost d (cost H β s₀ ℓ) 1) z₀ z ρ d)

variable {s a data}
variable (g : Returns s a data u γ Z ν S p H β s₀ ℓ z₀ z ρ d)
    (hZ : AnalyticAt ℝ Z 0)
    (hd : ∃ b : ℕ → Modes v, Tendsto b atTop (𝓝 0) ∧ b =ᶠ[Depth.visit ν S p Q s₀ ℓ] d)

include g hZ hd

theorem Returns.identifies {hν : IsFreeBoundaryState betaChi ν}
    (hS : IsRawField S) (hp : p ≠ 0) (hw : Equator.Rigid.Measured ν S p)
    (hQ : Q ∈ clusterLaws ν S p) (hℓ : 0 < ℓ)
    (ho : Selection.Scale.OneLoss O)
    (ht : ∀ n, Nonempty (Period.Test a.drift O a.experiment.zero (Period.Metric.setupGram s) n))
    (h₀ : Identify.Reads hν F u.val (mesh s₀ ℓ) z₀) :
    Identifies ν S p Q s₀ ℓ z (Z 0) := by
  have : FiniteDimensional ℝ (Modes v) := fixedEigen_finite v.system v.orthogonal 3
  obtain ⟨k,f,hf,hi⟩ := (Period.discrete ht).generators a.experiment.zero a.experiment.flat ho.growth
  refine h₀.identifies_outer hS hp hw hQ hℓ hd data.project ?_
  intro σ hσ hμ
  obtain ⟨r⟩ := g k f hf hi σ hσ hμ
  exact r.change a.experiment.drift_zero a.experiment.drift_flat hZ

theorem Returns.observed (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Envelope H ℓ)
    (hδ : 0 < δ) {b : Wide} (hub : u.val ≤ b.val) (hz : Z 0 = F.slice o u.width) :
    Observed s a B hδ u b γ Z ν S p H β s₀ ℓ z ρ d := by
  have : FiniteDimensional ℝ (Modes v) := fixedEigen_finite v.system v.orthogonal 3
  intro y e I hm he hl hr hi _ k f hf hF σ hσ hμ
  obtain ⟨r⟩ := g k f hf hF σ hσ hμ
  have hv : map σ atTop ≤ Depth.visit ν S p Q s₀ ℓ :=
    (tendsto_probe_visit_iff hν hS hp (vanishing_mesh s₀ hℓ)).mpr ⟨hσ,hμ⟩
  obtain ⟨y₀,ha,heq⟩ := hd
  have had : Tendsto d (map σ atTop) (𝓝 0) := (ha.mono_left hσ).congr' (heq.filter_mono hv)
  have hw : ∀ n, 0 < cost H β s₀ ℓ n := fun _ =>
    add_pos_of_nonneg_of_pos (hH.nonneg _) (error_pos _ _)
  exact r.observation a.experiment.drift_zero a.experiment.drift_flat hZ
    (positiveScale hw ((hH.tendsto_cost s₀ hℓ hβ).mono_left hσ) had Nat.one_pos)
    (Radial.Measured.displacement hw d 1) hz hub hδ.le y e I hm he hl hr hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
