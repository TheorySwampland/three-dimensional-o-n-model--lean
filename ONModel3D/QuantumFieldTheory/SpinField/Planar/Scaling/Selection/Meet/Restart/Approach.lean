module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Weak

/-! The free-box comparison is needed only in the neighborhood of
the specified cluster and separately at each terminal radius. The
width and the restart depth have their own order of limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart

open Reference Terminal Critical MeasureTheory Filter NonGaussian
open Recovery.Layer.Band
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology

def approach (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily) (p : RealTest)
    (μ : FieldLaw 2) : Filter ℕ :=
  atTop ⊓ comap (fun L => law ν S (probeUnit ν S p) (mesh L)) (𝓝 μ)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {μ : FieldLaw 2} {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r : ℕ} {K : Channel (width r) A} {U : Reader A} {q : Letters A}

theorem approach_neBot (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) : (approach ν S p μ).NeBot := by
  obtain ⟨L,hL,hl⟩ := odd_cluster hν hS hp hμ
  exact (show Tendsto L atTop (approach ν S p μ) from
    tendsto_inf.mpr ⟨hL,tendsto_comap_iff.mpr hl⟩).neBot

theorem along :
    Tendsto (fun L => law ν S (probeUnit ν S p) (mesh L)) (approach ν S p μ) (𝓝 μ) :=
  tendsto_comap.mono_left inf_le_right

def Small (ν : ProbabilityMeasure (SpinConfiguration 2)) (hS : IsRawField S)
    (p : RealTest) (μ : FieldLaw 2) (hc : Mixing.Interior K) (hU : Tight U) (δ : ℝ) : Prop :=
  ∀ j : ℕ, 17 ≤ j → ∀ᶠ n in atTop, ∀ᶠ L in approach ν S p μ,
    (Tree.iterate (rule hc) (sensor hU hS (probeUnit ν S p) L) n).output.Small j (domain j) δ

theorem Small.visits (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p)
    {hc : Mixing.Interior K} {hU : Tight U} {δ : ℝ} (hs : Small ν hS p μ hc hU δ)
    (hu : Regular U)
    (he : ∀ V x, Tendsto (fun n => entries (K.push^[n] (U.sensor.draw μ)) V x)
      atTop (𝓝 (entries q V x))) :
    ∀ t j, 17 ≤ j → Tree.Visits ν q.toMeasure id (Tree.power (rule hc) t) j δ := by
  have := approach_neBot hν hS hp hμ
  have ha := hu.samples hU hS (R := id) (along (ν := ν) (S := S) (p := p) (μ := μ))
  exact fun t j hj => ha.visits hc he (hs j hj) t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart
