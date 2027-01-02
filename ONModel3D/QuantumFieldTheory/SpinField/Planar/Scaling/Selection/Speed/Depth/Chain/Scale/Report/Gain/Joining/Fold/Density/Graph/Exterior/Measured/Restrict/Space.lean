module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Agreement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Dynamic.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Endpoint.Pattern
import Mathlib.Tactic.Abel

/-! Test the old state both alone and with one outer template. The test class is linear and closed under the subtraction performed at a cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Restrict

open Network Network.Flow Finset WordJet
open Flow.Mark (Space Book token)
open Flow.Mark.Book (sphere)
open Reconcile.Dynamic (state dual erase packet pairing)
open Reconcile
open Graph.Measure (Agrees Supported)
open scoped Classical Matrix

variable {κ : Type} {F : Frame κ} {b : Book κ}
    {L L' : Space Direction →ₗ[Direction] Direction} {P : ℕ}
    {O : Multiset Flow.Mark.Leg → Prop} {X Y : Space Direction}


structure Same (P : ℕ) (L L' : Space Direction →ₗ[Direction] Direction)
    (X : Space Direction) : Prop where
  read : L' X = L X
  tested : ∀ v : Flow.Family, v.1 ≤ P →
    L' (Flow.Mark.word Direction v * X) = L (Flow.Mark.word Direction v * X)

theorem Same.sub (h : Same P L L' X) (g : Same P L L' Y) :
    Same P L L' (X-Y) := by
  refine ⟨by rw [map_sub,map_sub,h.read,g.read],fun v hv => ?_⟩
  rw [mul_sub,map_sub,map_sub,h.tested v hv,g.tested v hv]

theorem Same.smul (h : Same P L L' X) (a : Direction) :
    Same P L L' (a • X) := by
  refine ⟨by rw [map_smul,map_smul,h.read],fun v hv => ?_⟩
  rw [mul_smul_comm,map_smul,map_smul,h.tested v hv]

theorem Same.sum {ι : Type} {s : Finset ι} {f : ι → Space Direction}
    (h : ∀ i ∈ s, Same P L L' (f i)) :
    Same P L L' (∑ i ∈ s, f i) := by
  refine ⟨?_,fun v hv => ?_⟩
  · rw [map_sum,map_sum]
    exact sum_congr rfl fun i hi => (h i hi).read
  rw [mul_sum,map_sum,map_sum]
  exact sum_congr rfl fun i hi => (h i hi).tested v hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Restrict
end
