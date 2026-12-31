module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Unweighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Discrete

/-! The input approximation depends only on the microscopic sensors and
the original rule. It survives all later choices of calibrated channels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open StatisticalMechanics NonGaussian
open UniqueCFT.Report (Law)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open LayerBridge.Exterior (read)
open scoped Classical Topology

variable {A : Type} [Fintype A] [Nonempty A] {m i k N : ℕ} {ι : Type}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {l : Filter ι}
    {H : Word A m → Law A} {β : Group3 →* Equiv.Perm A}

open Translation (Approximates Tilt)

namespace Sample

def moment (a : Sample A m) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (H : Word A m → Law A) (V : Finset Site) (x : ↥V → Word A m) : ℝ :=
  ∫ σ, ∏ z : ↥V, ((a.base H).start H (read a.layout.region σ) z.val).mass (x z)
    ∂ν.toMeasure

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {r : Tier.Route A (Word A m)} {u : ℕ × ℕ → Sample A m}
    {D : ℕ × ℕ → ℕ → Site → Word A m → Law A}
    {U : Type} [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {J : Word A m → Law U} {b : U → A} {G : Balance.Book (Word A m) U}
    {T : ℕ → Tilt (Word A m)} {hν : IsFreeBoundaryState betaChi ν}

def Prior (u : ℕ × ℕ → Sample A m) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (H : Word A m → Law A) (T : ℕ → Tilt (Word A m)) : Prop :=
  ∀ V : Finset Site, ∀ᶠ n in atTop, ∀ x : ↥(V ∪ (T n).zone) → Word A m,
    Tendsto (fun j => (u (n,j)).moment ν H (V ∪ (T n).zone) x) atTop
      (𝓝 (entries (T n).base (V ∪ (T n).zone) x))

theorem Prior.approximates (h : Prior u ν r.kernel T) (t : Balance.Track A r J b G)
    (he : (family r.kernel u hν D).Expands (atTop.curry atTop))
    (hz : ∀ᶠ n in atTop, ∀ᶠ j in atTop, (T n).zone ⊆ (u (n,j)).layout.leaf) :
    Approximates T (fun j => ((family r.kernel u hν D).volume t j).unweighted) := by
  intro V
  obtain ⟨N,hN⟩ := (StatisticalMechanics.eventually_subset_box V).exists
  have hv : ∀ᶠ n in atTop, ∀ᶠ j in atTop, box N ⊆ (u (n,j)).layout.leaf := he.base N
  filter_upwards [hv,hz,h V] with n hn hs hp
  intro x
  refine (hp x).congr' ?_
  filter_upwards [hn,hs] with j hj hj'
  exact ((u (n,j)).raw r.kernel (D (n,j)) |>.unweighted_entries t (u (n,j)).prices hν
    (union_subset (hN.trans hj) hj') x).symm

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
