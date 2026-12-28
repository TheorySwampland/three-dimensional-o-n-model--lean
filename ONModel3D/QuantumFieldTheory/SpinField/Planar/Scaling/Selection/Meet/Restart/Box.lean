module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Unit

/-! The free lattice test and the probability restart can both be
performed in the actual box unit. Only the original probe cluster
needs the similarity and inversion identities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart

open Reference Reading Reading.Orbit MeasureTheory Filter NonGaussian Stress Critical
open Recovery.Layer.Band
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {μ : FieldLaw 2} {Δ : ℝ}

def joint (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily)
    (p : RealTest) (μ : FieldLaw 2) (c : Spacing) : Filter ℕ :=
  approach ν S p μ ⊓ comap (fun L => law ν S (boxUnit hν) (mesh L))
    (𝓝 (μ.map (fun ω => c.val • ω)))

theorem joint_neBot (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) :
    ∃ c : Spacing, (joint hν S p μ c).NeBot := by
  obtain ⟨c,L,hL,hl,hb⟩ := box_cluster hν hS hp hμ
  have ha : Tendsto L atTop (approach ν S p μ) :=
    tendsto_inf.mpr ⟨hL,tendsto_comap_iff.mpr hl⟩
  exact ⟨c,(show Tendsto L atTop (joint hν S p μ c) from
    tendsto_inf.mpr ⟨ha,tendsto_comap_iff.mpr hb⟩).neBot⟩

theorem box_prediction (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ) :
    ∃ (δ : ℝ) (c : Spacing), 0 < δ ∧ (joint hν S p μ c).NeBot ∧
    ∀ {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
      [MeasurableSpace A] [BorelSpace A] [Nonempty A]
      {r : ℕ} {K : Channel (width r) A} {U : Reader A} {T : Table A}
      (hc : Mixing.Interior K) (hU : Tight U), Regular U →
      (∀ V x, Tendsto (fun n => entries
        (K.push^[n] (U.sensor.draw (μ.map (fun ω => c.val • ω)))) V x) atTop (𝓝 (T V x))) →
      (∀ j : ℕ, 17 ≤ j → ∀ᶠ n in atTop, ∀ᶠ L in joint hν S p μ c,
        (Tree.iterate (Terminal.rule hc) (sensor hU hS (boxUnit hν) L) n).output.Small
          j (domain j) δ) →
      ∃ (q : Letters A) (hq : Stationary K T q) (e : Estimates hq.fixed), ∀ m : ℕ,
        let P := e.prediction m
        ‖P.posterior.comp (Coupling.remove P.tests.mass P.average)‖ < 1 := by
  obtain ⟨δ,hδ,h⟩ := Terminal.prediction hν hS hμ hΔ
  obtain ⟨c,hc'⟩ := joint_neBot hν hS hp hμ
  refine ⟨δ,c,hδ,hc',?_⟩
  intro A _ _ _ _ _ _ r K U T hc hU hu he hs
  have hv : Tendsto (fun L => law ν S (boxUnit hν) (mesh L)) (joint hν S p μ c)
      (𝓝 (μ.map (fun ω => c.val • ω))) := tendsto_comap.mono_left inf_le_right
  have ha := hu.samples hU hS (R := id) hv
  rw [← draw_rescale] at ha he
  obtain ⟨q,hq,_⟩ := K.stationary_of_iterate (homogeneous hΔ (rescale c U)) he
  rw [← hq.table] at he
  exact ⟨q,hq,h hc hq.fixed (hU.rescale c).local he
    (fun t j hj => ha.visits hc he (hs j hj) t)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart
