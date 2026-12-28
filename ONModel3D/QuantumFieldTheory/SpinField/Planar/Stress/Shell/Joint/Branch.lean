module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Joint.Ambient

/-!
# An arm cut between its two sections

Applying the pinning comparison with two retained volumes gives a
channel whose cost is the product of their pinning costs.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter
open MeasureTheory hiding average
open scoped Topology

namespace Joint

open Construction.WallGate

variable {K : Type} [Fintype K] {Ω Γ : Finset Site}
    {D S T : K → Finset Site} {C : K → ℝ} {β : ℝ}

/-- The two pieces after separating an arm at an intermediate section.
The inner piece carries the input T. The outer piece carries the output S. -/
structure Branch (β A : ℝ) (D S T : Finset Site) where
  piece : Bool → Finset Site
  seam : Bool → Finset Site
  layout : Family D piece (fun i => cond i S T) seam
  price : 0 < A
  pay : ∀ i, Cost β (piece i) (cond i S T) (seam i) A

namespace Branch

variable {A : ℝ} {U X Y : Finset Site} (b : Branch β A U X Y)

include b

theorem inner : Y ⊆ U :=
  (b.layout.observed false).trans (b.layout.contains false)

theorem outer : X ⊆ U :=
  (b.layout.observed true).trans (b.layout.contains true)

theorem disjoint : Disjoint X Y :=
  (b.layout.separated (show true ≠ false by decide)).mono
    (b.layout.observed true) (b.layout.observed false)

theorem margin (o : ↥Ω) (hβ : 0 ≤ β) (hu : U ⊆ Ω) (a : ↥Ω → Circle) :
    marginal (region Ω X ∪ region Ω Y) (induced β o U) a ≤
      A ^ 2 * marginal (region Ω X) (induced β o (b.piece true)) a *
        marginal (region Ω Y) (induced β o (b.piece false)) a := by
  have he : unionOf (fun i => cond i X Y) = X ∪ Y := by
    ext x
    rw [mem_unionOf, Finset.mem_union]
    simp [Bool.exists_bool, or_comm]
  have h := family_marginal b.layout hu o hβ (C := fun _ => A)
    (fun _ => b.price) b.pay a
  rw [he, region_union, Fintype.prod_bool, Fintype.prod_bool] at h
  simpa only [Bool.cond_true, Bool.cond_false, sq, mul_assoc] using h

def channel (o : ↥Ω) (hβ : 0 ≤ β) (hu : U ⊆ Ω) : Channel ↥Ω where
  site := region Ω U
  inner := region Ω Y
  outer := region Ω X
  inside := region_mono b.inner
  outside := region_mono b.outer
  separate := region_disjoint b.disjoint
  weight := induced β o U
  localWeight := induced_depends β o hu
  positive := positive_graph _ _ _
  source := induced β o (b.piece false)
  target := induced β o (b.piece true)
  source_pos := positive_graph _ _ _
  target_pos := positive_graph _ _ _
  cost := A^2
  cost_pos := pow_pos b.price _
  cut := b.margin o hβ hu

end Branch

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
