module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Moving
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Rectangle

/-! On a vanishing mesh, rounding either end of a moving interval
preserves the limiting face. The open interior and the open exterior
use different rounding conventions at lattice points on a face. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Boundary.Mesh

open Critical Filter QFTInfra.Foundation
open Block
open scoped Topology

variable {a : ℕ → Spacing} {u v : Point 2} {U V : ℕ → Point 2}

private theorem rounded (ha : Vanishing a) (hu : Tendsto U atTop (𝓝 u)) {b : ℕ → Site}
    (h : ∀ i j, |location (a i) (b i) j - U i j| ≤ (a i).val) :
    Tendsto (fun i => location (a i) (b i)) atTop (𝓝 u) := by
  refine tendsto_pi_nhds.mpr fun j => ?_
  have ht : Tendsto (fun i => location (a i) (b i) j - U i j) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun i => by simpa only [Real.dist_eq,sub_zero] using h i j) ha
  simpa only [zero_add,sub_add_cancel] using ht.add (tendsto_pi_nhds.mp hu j)

theorem inside (ha : Vanishing a) (hw : ∀ j, u j < v j)
    (hu : Tendsto U atTop (𝓝 u)) (hv : Tendsto V atTop (𝓝 v)) :
    Unit.Moving (Placement.inside u v) a
      (fun n => location (a n) ⁻¹' Placement.inside (U n) (V n)) :=
  ⟨u,v,fun n => Unit.opened (a n) (U n) (V n),hw,
    rounded ha hu (fun n j => (Unit.control (a n) (U n) (V n) j).1),
    rounded ha hv (fun n j => (Unit.control (a n) (U n) (V n) j).2.1),
    .inl ⟨rfl,.of_forall fun n => Unit.opened_eq (a n) (U n) (V n)⟩⟩

theorem outside (ha : Vanishing a) (hw : ∀ j, u j < v j)
    (hu : Tendsto U atTop (𝓝 u)) (hv : Tendsto V atTop (𝓝 v)) :
    Unit.Moving (Placement.outside u v) a
      (fun n => location (a n) ⁻¹' Placement.outside (U n) (V n)) :=
  ⟨u,v,fun n => Unit.closed (a n) (U n) (V n),hw,
    rounded ha hu (fun n j => (Unit.control (a n) (U n) (V n) j).2.2.1),
    rounded ha hv (fun n j => (Unit.control (a n) (U n) (V n) j).2.2.2),
    .inr ⟨rfl,.of_forall fun n => Unit.closed_eq (a n) (U n) (V n)⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Boundary.Mesh
