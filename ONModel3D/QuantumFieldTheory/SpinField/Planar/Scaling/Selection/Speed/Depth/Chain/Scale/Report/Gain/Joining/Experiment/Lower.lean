module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Under
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Aligned

/-! A fixed earlier cut belongs to the same accepted window. On the central
chart its raw letters therefore agree with the earlier physical reader. -/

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

open Translation.Placement (ancestor)
open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Recovery.Layer.Band.Tree (offset grouped child push)
open Carrier.Spin.Drive (Spans)

namespace Profile

variable {F : Filter ℕ} {a b t K₀ : ι → ℕ} {p : ℕ → Letters A}
    {L : ℕ} {P : ∀ i, Sensor A 0 (Chain.radius m L i)}
    {c : ∀ i, Profile ν r κ η (u i).depth}

theorem Local.lowest {x : Sample A m} {y : Profile ν r κ η x.depth}
    (h : Local x y N) {z : Site} (hz : ancestor m (x.depth+2) z ∈ box N)
    (σ : SpinConfiguration 2) : x.lowest r.kernel σ z = y.sensor.read σ z := by
  have hh : index 0 m z ∈ box (reach m (x.depth+1) N) :=
    Reading.anchored.mp hz
  rw [Sample.lowest,dite_eq_left (h.room hh),(h.cell _ hh _ _).2]
  exact congrArg (y.sensor.read σ) (add_sub_cancel _ _)

theorem earlier (h : Spans F l a K₀)
    (hs : ∀ᶠ i in F, P (i+1) = Tier.coarse (grouped (P i) m) r.kernel)
    (ht : ∀ᶠ i in l, b i+(u i).depth+1 ≤ 3*K₀ i+1)
    (hz : ∀ᶠ i in l, Aligned p P (c i) (a i+b i) (t i))
    (hc : ∀ᶠ i in l, Local (u i) (c i) N)
    (hd : ∀ᶠ i in l, k+1 ≤ (u i).depth) :
    ∀ᶠ i in l, ∀ z, ancestor m (k+1) z ∈ box N → ∀ d σ,
      (u i).rawReader r.kernel (k+1) σ (child m z d) =
        (P (stop a b u i - (k+1))).read σ (child m z d) := by
  filter_upwards [h _ hs,ht,hz,hc,hd] with i hi hj hx he hk
  intro z hw d σ
  have hm (j : ℕ) (hj' : j ≤ (u i).depth) :
      (P (a i+b i+j)).read σ =
        (push (fun _ => r.kernel))^[j] ((c i).sensor.read σ) := by
    induction j with
    | zero => exact congrFun hx.2.2.1.symm σ
    | succ j ih =>
      have hu : P (a i+b i+j+1) = Tier.coarse (grouped (P (a i+b i+j)) m) r.kernel := by
        rw [add_assoc (a i) (b i) j]
        exact hi _ (by omega)
      rw [← add_assoc,hu,Function.iterate_succ_apply',← ih (by omega)]
      rfl
  rw [show stop a b u i - (k+1) = a i+b i+((u i).depth-k) by unfold stop; omega,
    hm _ (Nat.sub_le _ _)]
  exact (u i).raw_prescribed _ hk σ _ d fun w hw' => he.lowest (by rw [hw']; exact hw) σ

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
