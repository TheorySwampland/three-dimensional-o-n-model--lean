module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Physical

/-! Even the entire changing finite chart converges at fixed outer index. This supplies a common marginal before any prices are applied. -/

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

def Whole (u : ℕ × ℕ → Sample A m) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (H : Word A m → Law A) (T : ℕ → Tilt (Word A m)) (s : ℕ → ℕ) : Prop :=
  ∀ᶠ n in atTop, ∀ x : ↥((T n).zone ∪ box (s n)) → Word A m,
    Tendsto (fun i => (u (n,i)).moment ν H ((T n).zone ∪ box (s n)) x) atTop
      (𝓝 (entries (T n).base ((T n).zone ∪ box (s n)) x))

omit [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
private theorem test_mass {X : Type} [MeasurableSpace X]
    (Y : Reference.Sensor X (Word A m)) (z : Site) (x : Word A m) :
    Stress.Fixed.Gap.Report.Test (fun σ => (Y.read σ z).mass x) 1 := by
  refine ⟨Y.measurable z x,fun σ => ?_⟩
  rw [abs_of_pos (Law.positive ..)]
  exact Law.le_one _ _

theorem Visits.whole (hv : Visits ν S p Q L u y w P o v k t s)
    (h : Accompanies hν S p Q m L W P)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hc : (Meet.Restart.joint hν S p Q c).NeBot) (hm : 0 < m) (hΔ : Stress.ConformalLaw Q Δ)
    (ha : Translation.Placement (normalizedLaw Q) (groupedReader W Δ m) R₀ T)
    (he : ∀ᶠ n in atTop, ∀ z ∈ box (s n), ∀ ω,
      (R₀ n).read ω z = (groupedReader W Δ m).sensor.read ω z)
    (ho : ∀ᶠ n in atTop, Outside hν S Q m L (fun i => u (n,i)) r.kernel
      (R₀ n) (shrink Δ m) (T n).zone (s n) (indices o v u n)) :
    Whole u ν r.kernel T s := by
  filter_upwards [hv.spans,hv.room,hv.localBox,hv.aligned,he,ho] with n hn hr hh hx he' ho'
  have hj := Profile.stop_tendsto (u := fun i => u (n,i)) hn hr
  have ha' := Profile.cut_read (u := fun i => u (n,i)) (c := fun i => y (n,i))
    hn hv.steps hr hx hh
  have ht := (Chain.on_axis hν hS hp hQ hc hm L).comp hj
  rw [Chain.joint_eq hν hS hp hQ hc] at ht
  have hl := Spin.Joint.normalized hν hS hp hQ ht
  obtain ⟨ρ,hρ,π,G,hg⟩ := Recovery.Plane.exists_realization (ν := ν) hS hl
  intro x
  rw [ha.base,Reference.Sensor.draw_entries]
  refine product (ρ := ⟨ρ,hρ⟩) (μ := ν) (ν := normalizedLaw Q) (I := ↥((T n).zone ∪ box (s n))) hg.mesh
    ((preserving hΔ m).comp hg.field)
    (fun i j => test_mass ((u (n,j)).readout r.kernel) i.val (x i))
    (fun i => test_mass (R₀ n) i.val (x i)) (fun i => ?_)
  by_cases hi : i.val ∈ box (s n)
  · exact center h hj hg (preserving hΔ m).measurable (euclidean he') ha' hi (x i)
  exact ho' hg i.val ((mem_union.mp i.property).resolve_right hi) hi (x i)

end Reading
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
