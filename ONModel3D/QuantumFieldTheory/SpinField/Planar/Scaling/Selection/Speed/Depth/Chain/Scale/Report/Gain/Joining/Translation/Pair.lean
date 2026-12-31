module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Append
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Count

/-! The two launches can be compared one initial active set at a time. The order of the remaining comparison drops by its cardinality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Attach

open Finset Filter Shield.Frontier.Letter
open Real (exp log)
open Joining.Precision.Partition (next count_next added_next free free_disjoint)
open scoped Classical Topology

namespace Launch

variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {T T' : Tilt A} {f : Test A} {s B c : ℝ} {m a k p D H d h : ℕ}

structure Paired (x : Launch T f s B c m a) (z : Launch T' f s B c m a)
    (p k D d h : ℕ) : Prop where
  mesh : x.grid.Capacity D
  count : (x.register.current 0).card ≤ p
  left : ∃ W, Common x z k W
  right : ∃ W, Common z x k W
  continuation : ∀ V ∈ x.active k, ∀ j, j+V.card ≤ k →
    Early m d h B c (jet (x.g V) j) (jet (z.g V) j)

theorem Paired.early {x : Launch T f s B c m a} {z : Launch T' f s B c m a}
    (e : Paired x z p k D d h) (hs : 0 < s) (hb : 0 ≤ B)
    (half : ∀ (G : Mesh Site) (R : Register Site) (S : Finset Site),
      G.Capacity D → (R.current 0).card ≤ p → ∀ r ≤ k,
        ((starts G R S).filter (fun V => V.card ≤ r)).card ≤ H) {r : ℕ} (hr : r ≤ k) :
    Early m (d+1) (H+h) B c (jet x.keepValue r) (jet z.keepValue r) := by
  obtain ⟨_,hx⟩ := e.left
  obtain ⟨_,hz⟩ := e.right
  rw [x.order hs,z.order hs,← hx.eq hz hr]
  refine Early.sum (x.active r) (half x.grid x.register T.zone e.mesh e.count r hr)
    hb fun V hv => ?_
  obtain ⟨hV,hl⟩ := mem_filter.mp hv
  exact e.continuation V (mem_filter.mpr ⟨hV,hl.trans hr⟩) _ (by omega)

end Launch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Attach
end
