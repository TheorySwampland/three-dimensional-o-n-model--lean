module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Uniform

/-! Keep the physical realization and the exact radial mesh when testing the original law against an additional magnetic observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Critical NonGaussian
open Carrier.Spin.Joint (Accompanies)
open Equator.Rigid (normalizedLaw)
open Translation (Tilt)
open scoped Classical Topology

namespace Reading

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {S : LatticeFamily} {Q : FieldLaw 2} {p : RealTest} {L m : ℕ}
    {W : Reader A} {c : Spacing} {P : ∀ i, Recovery.Letter.Sensor A 0 (Chain.radius m L i)}
    {u : ℕ × ℕ → Sample A m} {T : ℕ → Tilt (Word A m)}
    {R₀ : ℕ → Reference.Sensor (Field 2) (Word A m)} {s : ℕ → ℕ}
    {r : Tier.Route A (Word A m)} {κ η Δ : ℝ} {w : ℕ → Letters A}
    {y : ∀ j, Profile ν r κ η (u j).depth} {o v k t : ℕ → ℕ → ℕ}


open Recovery.Layer.Band.Tree (combine extent)
open Recovery.Plane (Realization)
open Translation.Placement (sample)

def Coupling (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (p : RealTest)
    (Q : FieldLaw 2) (L : ℕ) (Δ : ℝ) (u : ℕ × ℕ → Sample A m)
    (y : ∀ j, Profile ν r κ η (u j).depth)
    (R : ℕ → Reference.Sensor (Field 2) (Word A m)) (Z : ℕ → Finset Site) : Prop :=
  ∀ᶠ n in atTop, ∃ j : ℕ → ℕ, Tendsto j atTop (Chain.axis ν S p Q m L) ∧
    (∀ᶠ i in atTop, combine (extent m (u (n,i)).depth) (y (n,i)).scale =
      Chain.radius m L (j i)) ∧
    ∃ (X : Type) (_ : MeasurableSpace X) (ρ : ProbabilityMeasure X)
      (π : ℕ → X → SpinConfiguration 2) (G : X → Field 2),
      Realization ρ.toMeasure ν.toMeasure (normalizedLaw Q) π G
        (fun i => Translation.Placement.sample hν S m L (j i)) ∧
      ∀ z ∈ Z n, Follow ρ.toMeasure (fun k => u (n,k)) r.kernel (R n) π (shrink Δ m ∘ G) z

theorem Visits.coupling (hv : Visits ν S p Q L u y w P o v k t s)
    (h : Accompanies hν S p Q m L W P)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hc : (Meet.Restart.joint hν S p Q c).NeBot) (hm : 0 < m) (hΔ : Stress.ConformalLaw Q Δ)
    (he : ∀ᶠ n in atTop, ∀ z ∈ box (s n), ∀ ω,
      (R₀ n).read ω z = (groupedReader W Δ m).sensor.read ω z)
    (ho : ∀ᶠ n in atTop, Outside hν S Q m L (fun i => u (n,i)) r.kernel
      (R₀ n) (shrink Δ m) (T n).zone (s n) (indices o v u n)) :
    Coupling hν S p Q L Δ u y R₀ (fun n => (T n).zone ∪ box (s n)) := by
  filter_upwards [hv.spans,hv.room,hv.localBox,hv.aligned,he,ho] with n hn hr hh hx he' ho'
  have hj := Profile.stop_tendsto (u := fun i => u (n,i)) hn hr
  have ha := Profile.cut_read (u := fun i => u (n,i)) (c := fun i => y (n,i))
    hn hv.steps hr hx hh
  have ht := (Chain.on_axis hν hS hp hQ hc hm L).comp hj
  rw [Chain.joint_eq hν hS hp hQ hc] at ht
  obtain ⟨ρ,hρ,π,G,hg⟩ := Recovery.Plane.exists_realization (ν := ν) hS (Spin.Joint.normalized hν hS hp hQ ht)
  refine ⟨indices o v u n,hj,?_,_,_,⟨ρ,hρ⟩,π,G,hg,fun z hz => ?_⟩
  · filter_upwards [hx] with i hi
    rw [hi.2.1]
    exact (Spin.family_radius (ℓ := fun j => Chain.radius m L (o n i + v n i+j))
      (m := m) (fun _ => rfl) (u (n,i)).depth).symm
  by_cases hi : z ∈ box (s n)
  · exact center h hj hg (preserving hΔ m).measurable (euclidean he') ha hi
  exact ho' hg z ((mem_union.mp hz).resolve_right hi) hi

end Reading
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
