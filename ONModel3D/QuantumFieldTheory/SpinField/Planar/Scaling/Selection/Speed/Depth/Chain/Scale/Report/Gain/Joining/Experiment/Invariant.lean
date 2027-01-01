module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Paired
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Trial

/-! Check the raw action on the pixel readers, the actual tilt and the
finite permutations. The test then supplies the entire sample symmetry. -/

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

open Recovery.Letter.Restart.Symmetry (digit site)
open Carrier.Spin (turn)
open Reading (tip)

namespace Sample

variable (a : Sample A m) (H : Word A m → Law A)

theorem symmetry {g : Group3} {S : Finset Site} (f : Turn a.layout A)
    (hc : f.Central β g S)
    (ht : ∀ z y, a.prices.factor (f.target z) (f.move z y) = a.prices.factor z y)
    (hm : ∀ z d, ∃ c, f.color z d = (β c).symm ∧ ∀ σ p e y,
      (a.lowest H (turn g⁻¹ σ) (a.pixel (f.target z).val (f.localMap z d) p e)).mass
        ((β c).symm y) =
      (a.lowest H σ (a.pixel z.val d (digit c.1 m ∘ p) (digit c.1 m e))).mass y) :
    a.Symmetry β H g S := by
  refine ⟨f,hc,ht,fun z d => ?_⟩
  obtain ⟨c,hc',he⟩ := hm z d
  refine ⟨c,hc',fun σ => ?_⟩
  let R := a.layout.grow (a.depth+1)
  have hl (v : ↥a.layout.leaf) := (a.layout.priced a.depth v.val).mpr v.property
  refine a.paired H c _ _ le_rfl (R.closed _ _ (hl z) _)
    (R.closed _ _ (hl (f.target z)) _) ?_
  simp only [a.layout.below (Nat.lt_succ_self _)]
  exact he σ

end Sample

namespace Pixels

variable [MeasurableSpace A] {T : Translation.Tilt (Word A m)} {τ δ D : ℝ}
    (p : Pixels A) (σ₀ : SpinConfiguration 2) (h : T.Disk δ D) (ht : |τ| < δ)
    (N n k : ℕ)

local notation "a" => (p.trial σ₀ h ht N n k)

theorem pixel (z : ↥(a).layout.leaf) (d : ↥(box m)) (v : Fin k → ↥(box m))
    (e : ↥(box m)) (σ : SpinConfiguration 2) :
    (a).lowest H σ ((a).pixel z.val d v e) = p.law ((a).pixel z.val d v e) σ := by
  unfold Sample.pixel
  rw [Sample.lowest_child,dite_eq_left ((a).tip_mem z.property d v)]
  rfl

end Pixels

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
