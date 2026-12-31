module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Test

/-! The selected window and the retained cut agree at every word of a
central chart. The cut index still tends to the physical axis. -/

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

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {r : Tier.Route A (Word A m)} {κ η : ℝ} {u : ι → Sample A m}
    {K : ι → ℕ → Site → Word A m → Law A}

open Recovery.Layer.Band.Tree (grouped iterate_read child)
open Carrier.Spin.Drive (Spans)

namespace Profile

variable {F : Filter ℕ} {a b k t : ι → ℕ}
    {p : ℕ → Letters A} {L : ℕ} {P : ∀ i, Sensor A 0 (Chain.radius m L i)}
    {c : ∀ i, Profile ν r κ η (u i).depth}

def stop (a b : ι → ℕ) (u : ι → Sample A m) (i : ι) := a i+b i+((u i).depth+1)

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem stop_tendsto (h : Spans F l a k) (ht : ∀ᶠ i in l, b i+(u i).depth+1 ≤ 3*k i+1) :
    Tendsto (stop a b u) l F := by
  refine tendsto_def.mpr fun S hS => ?_
  filter_upwards [h (· ∈ S) hS,ht] with i hi hj
  change a i+b i+((u i).depth+1) ∈ S
  rw [add_assoc]
  exact hi _ (by omega)

theorem cut_read (h : Spans F l a k)
    (hs : ∀ᶠ i in F, P (i+1) = Tier.coarse (grouped (P i) m) r.kernel)
    (ht : ∀ᶠ i in l, b i+(u i).depth+1 ≤ 3*k i+1)
    (hz : ∀ᶠ i in l, Aligned p P (c i) (a i+b i) (t i))
    (hc : ∀ᶠ i in l, Local (u i) (c i) N) :
    ∀ᶠ i in l, ∀ z ∈ box N, ∀ σ,
      ((u i).readout r.kernel).read σ z = (grouped (P (stop a b u i)) m).read σ z := by
  filter_upwards [h _ hs,ht,hz,hc] with i hi hj hx he
  intro z hz σ
  have hf : (P (stop a b u i)).read σ =
      (Recovery.Layer.Band.Tree.iterate (fun _ => r.kernel) (P (a i+b i)) (u i).depth).output.read σ := by
    refine Spin.family_read (ℓ := fun j => Chain.radius m L (a i+b i+j))
      (P := fun j => P (a i+b i+j)) (T := fun _ => r.kernel)
      ?_ (Nat.lt_succ_self (u i).depth) σ
    intro j hj' τ
    have hm : P (a i+b i+j+1) = Tier.coarse (grouped (P (a i+b i+j)) m) r.kernel := by
      rw [add_assoc (a i) (b i) j]
      exact hi _ (by omega)
    change (P (a i+b i+j+1)).read τ = _
    rw [hm]
    rfl
  refine (he.cut hz σ).trans ?_
  rw [iterate_read] at hf
  refine congrArg Law.array (funext fun d => ?_)
  change (Recovery.Layer.Band.Tree.iterate (fun _ => r.kernel) (c i).sensor (u i).depth).output.read
    σ (child m z d) = (P (stop a b u i)).read σ (child m z d)
  rw [iterate_read,hx.2.2.1,hf]

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
