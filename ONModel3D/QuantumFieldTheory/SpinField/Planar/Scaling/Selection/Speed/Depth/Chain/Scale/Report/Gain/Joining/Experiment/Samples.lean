module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Boxes

/-! Along the nested filter the number of priced and padded cells is fixed
at each outer index. All the finite volume hypotheses use these layouts. -/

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

open Recovery.Layer.Band.Tree (child push)
variable {z : Site}

open Stress.Fixed.Construction.Mesh.Root.Block (index mem_tile tile)
open Recovery.Layer.Band.Tree (child_mem)
open Translation (Tilt)
open Layout (forest)

namespace Pixels

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {r : Tier.Route A (Word A m)} {κ η : ℝ} {τ δ D : ℝ}
    {T : ℕ → Tilt (Word A m)} (p : ℕ × ℕ → Pixels A) (σ : SpinConfiguration 2)
    (h : ∀ n, (T n).Disk δ D) (ht : |τ| < δ)
    (s : ℕ → ℕ) (d : ℕ × ℕ → ℕ)

def samples (j : ℕ × ℕ) := (p j).trial σ (h j.1) ht (s j.1) j.1 (d j)

local notation "u" => samples p σ h ht s d

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem zones : ∀ᶠ n in atTop, ∀ᶠ i in atTop, (T n).zone ⊆ (u (n,i)).layout.leaf :=
  .of_forall fun n => .of_forall fun i => (p (n,i)).covers σ (h n) ht

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem prices : ∀ᶠ n in atTop, ∀ᶠ i in atTop, ∀ z a, (u (n,i)).prices.factor z a =
    (1+(T n).u z.val a τ).re :=
  .of_forall fun _ => .of_forall fun _ _ _ => rfl

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem all_regular : ∀ᶠ j in (atTop.curry atTop : Filter (ℕ × ℕ)), ∀ i z,
    ((u j).layout.grow ((u j).depth+1)).Regular i z :=
  .of_forall fun j => (p j).regular σ (h j.1) ht

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem around (hs : Tendsto s atTop atTop) (i N : ℕ) :
    ∀ᶠ n in atTop, ∀ᶠ j in atTop, (u (n,j)).layout.Around i N := by
  filter_upwards [eventually_ge_atTop (i+1),
    hs.eventually (eventually_ge_atTop (reach m (i+1) N))] with n hn hr
  exact .of_forall fun j => Layout.around_forest hn
    ((Critical.Cut.box_subset hr).trans subset_union_right)

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem fixed : ∀ᶠ n in atTop, ∃ N, ∀ᶠ j in atTop, (u (n,j)).layout.leaf.card = N :=
  .of_forall fun n => ⟨((T n).zone ∪ box (s n)).card,.of_forall fun _ => rfl⟩

end Pixels

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
