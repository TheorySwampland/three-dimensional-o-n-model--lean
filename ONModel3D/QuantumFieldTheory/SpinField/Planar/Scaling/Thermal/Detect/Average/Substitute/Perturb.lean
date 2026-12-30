module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Perturb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Joint.Probability
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Joint.Bad
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Pair
import Mathlib.Tactic.Positivity

/-! From row bounds to the perturbation of the actual posterior, in
every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Substitute

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Trial Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

variable {β : ℝ}

open Filter Finset
open Plan.Scale (sigma margin)
open Plan.Row (B Estimates)
open Magnetic (Tag)
open Magnetic.Signs (price interaction)
open Magnetic.Signs.Tail (rate Small)
open Magnetic.Joint
variable {ν : Channel.State} {X N α h H u : ℝ} {q r : ℕ} {A : Finset Magnetic.Tag}
    {D : Finset White.Tag} {j : Magnetic.Tag} {m : Magnetic.Tag → ℝ} {c : Copies X D 1}

open StatisticalMechanics

open LayerBridge.Surface (InRegion)

variable {η : Channel.State} {U L Z T Q : Finset Site}
    {D' : Finset White.Tag} {A' : Finset Magnetic.Tag}

/-- The perturbation hypothesis at a single visit follows from the
nine lattice row estimates. Only the reports inside T are tested.
All Gaussian and magnetic reports appear in the resulting posterior. -/
theorem row (t : Threshold α h H N) (z : Plan.Row.Estimates ν A j D (Copy.b c) m N α h H)
    (hν : Row β ν) (hη : LayerBridge.Surface.InRegion β U η)
    (hL : L ∪ Z ⊆ U) (hZ : Disjoint Z L) (ht : T ⊆ U \ (L ∪ Z))
    (hn : neighborhood T \ T ⊆ L ∪ Z) (hq : Q ⊆ T)
    (hw : Magnetic.Joint.Lattice β ν (T \ Q) (A ∪ c.labels) m (Plan.Row.B ν))
    (hs : Magnetic.Joint.Lattice β ν T (insert j A ∪ c.labels) m (Plan.Row.B ν))
    (hc : Disjoint (insert j A) c.labels) (hj : j ∉ A)
    (hm : ∀ i ∈ insert j A, 0 ≤ m i) (hcard : ((insert j A).card:ℝ) ≤ N^4)
    (hsep : Magnetic.Joint.Separated T D D' A A') :
    Perturbation β η X U L Z Q D' A' j (N^(-(Plan.Scale.margin α / 4096))) (1/N^49)
      (Magnetic.Joint.bad β η X U (L ∪ Z) D A j Q (N^(-(Plan.Scale.margin α / 4096)))) := by
  obtain ⟨r,q,t⟩ := t
  have hu := hs.inside j (mem_union_left _ (mem_insert_self ..))
  refine Perturbation.localize hsep hη hL hZ ht hn hq hu ?_
  have hv : 0 < N^(-(Plan.Scale.margin α / 4096)) := Real.rpow_pos_of_pos t.pos _
  have hv' : N^(-(Plan.Scale.margin α / 4096)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos t.one (by unfold Plan.Scale.margin; exact neg_nonpos.mpr (by positivity))
  exact (Magnetic.Joint.pinned hν hη hL ht hn hq hw hs (Plan.Row.symm ν) hc hj (Subset.refl _)
    ((Order.control t) z hν hj hm hcard) hv hv').trans (t.charge hcard)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Substitute
end
