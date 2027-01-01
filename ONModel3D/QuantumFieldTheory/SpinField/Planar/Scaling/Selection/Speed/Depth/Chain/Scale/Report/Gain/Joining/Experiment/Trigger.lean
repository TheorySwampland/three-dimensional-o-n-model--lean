module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Checked

/-! All requested coarse and fine comparisons at a fixed depth involve a
finite set of sites. They can be imposed on the very same visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Filter MeasureTheory Reference NonGaussian
open Equator.Rigid (axialUnit normalizedLaw)
open Recovery.Letter (Word)
open Recovery.Smooth.Exterior
open Recovery.Smooth.Exterior.Ball (values)
open Translation (Tilt)
open Translation.Placement
open scoped Classical Topology

namespace Reading

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2}
    {S : LatticeFamily} {p : RealTest} {c : Spacing} {m L : ℕ} {Δ : ℝ}
    {hν : IsFreeBoundaryState betaChi ν}
    {u : Decoder Index A} {Y : Reader (Word A m)}
    {T : ℕ → Tilt (Word A m)} {s : ℕ → ℕ}
    {d : ∀ n, Outer (normalizedLaw Q) Y n (s n) (T n).zone}
    {q : Sequence (normalizedLaw Q) Y} {q' : FineFamily (normalizedLaw Q) u Δ m}
    {ε : ℕ → ℝ} {D : ℕ × ℕ → ℕ}

def Trigger (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily)
    (m L : ℕ) (Δ : ℝ) {T : ℕ → Tilt (Word A m)} {Y : Reader (Word A m)}
    (d : ∀ n, Outer (normalizedLaw Q) Y n (s n) (T n).zone)
    (q : Sequence (normalizedLaw Q) Y) (q' : FineFamily (normalizedLaw Q) u Δ m)
    (D : ℕ × ℕ → ℕ) (ε : ℕ → ℝ) (n i j : ℕ) : Prop :=
  (∀ z, ∀ hz : z ∈ (T n).zone, ∀ hu : z ∉ box (s n),
    Checked ν.toMeasure (Translation.Placement.sample hν S m L j) (shrink Δ m) q (d n _ hz hu)
      (D (n,i)+1) (ε i)) ∧
    FineTests hν S m L Δ (d n) q' (D (n,i)) (ε i) j

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem trigger (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hc : (Meet.Restart.joint hν S p Q c).NeBot)
    (hm : 0 < m) [(Chain.axis ν S p Q m L).IsCountablyGenerated] (hΔ : Stress.ConformalLaw Q Δ)
    (d : ∀ n, Outer (normalizedLaw Q) Y n (s n) (T n).zone)
    (q : Sequence (normalizedLaw Q) Y) (q' : FineFamily (normalizedLaw Q) u Δ m)
    (D : ℕ × ℕ → ℕ) (he : ∀ i, 0 < ε i) (n i : ℕ) :
    ∀ᶠ j in Chain.axis ν S p Q m L, Trigger hν S m L Δ d q q' D ε n i j := by
  refine Eventually.and ?_ (fine_schedule (L := L) hν hS hp hQ hc hm hΔ (d n) q' (D (n,i)) (he i))
  let Z := ↥((T n).zone \ box (s n))
  let f := fun z : Z => d n z.val (Finset.mem_sdiff.mp z.property).1
    (Finset.mem_sdiff.mp z.property).2
  have h := schedule (L := L) hν hS hp hQ hc hm (continuous_shrink Δ m)
    (preserving hΔ m) q f (D (n,i)+1) (he i)
  exact h.mono fun _ hj z hz hu => hj ⟨z,Finset.mem_sdiff.mpr ⟨hz,hu⟩⟩

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
