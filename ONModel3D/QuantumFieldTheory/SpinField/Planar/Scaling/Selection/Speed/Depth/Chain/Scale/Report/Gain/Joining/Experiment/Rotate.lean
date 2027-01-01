module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Addresses

/-! A simultaneous change of every digit is the signed spatial action on
the terminal pixel. It commutes with the masked raw sensor. -/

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

open Carrier.Spin (turn Covariant carryWord)
open Recovery.Letter.Restart.Symmetry (digit site)
open Recovery.Layer.Band.Tree (child)
open Reading (tip)

namespace Exchange

variable {Z : Finset Site} {g : Group3}

open Translation.Placement (ancestor ancestor_child)
open Carrier.Spin (child_site site_inverse')
open Recovery.Letter.Restart.Symmetry (Space)

def spot (z : Site) (d : ↥(box m)) (r : Fin k → ↥(box m)) (e : ↥(box m)) :=
  child m (tip m k (child m z d) r) e

private theorem tip_root (z : Site) (r : Fin k → ↥(box m)) :
    ancestor m k (tip m k z r) = z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [tip,Reading.ancestor_add m k 1,ih,ancestor_child,ancestor]

theorem spot_root (z : Site) (d : ↥(box m)) (r : Fin k → ↥(box m)) (e : ↥(box m)) :
    ancestor m (k+2) (spot z d r e) = z := by
  rw [spot,ancestor_child,Reading.ancestor_add m k 1,tip_root,ancestor_child,ancestor]

private theorem moved (u : Space) (z : Site) (r : Fin k → ↥(box m)) :
    tip m k (site u z) (digit u m ∘ r) = site u (tip m k z r) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [tip,tip,Function.comp_apply,child_site]
    exact ih _ (Fin.tail r)

theorem spot_site (u : Space) (z : Site) (d : ↥(box m)) (r : Fin k → ↥(box m)) (e : ↥(box m)) :
    spot (site u z) (digit u m d) (digit u m ∘ r) (digit u m e) = site u (spot z d r e) := by
  rw [spot,spot,child_site,moved,child_site]

omit [Nonempty A] in
theorem rotated {ℓ : ℕ} {P : Sensor A 0 ℓ} (h : Covariant β (Carrier.reader P))
    (g : Group3) (σ : SpinConfiguration 2) (x : Site) (y : A) :
    (P.read (turn g⁻¹ σ) x).mass ((β g).symm y) = (P.read σ (site g.1 x)).mass y := by
  have hv := h g⁻¹ σ (site g.1 x) y
  rw [map_inv,show (g⁻¹).1 = g.1⁻¹ from rfl,site_inverse'] at hv
  exact hv

end Exchange

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
