module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Count.Center
import Mathlib.Tactic.Positivity

/-! Confine all layer visits to a fixed larger square by charging
the complement of that square. The finite box need only contain
the smaller neighborhood on which the input is used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return

open NonGaussian.Bridge
open NonGaussian.Threshold (betaChi_pos)
open Record.Contact (around around_mem)
open Equator.Window.Bridge.Transit (Projection)
open scoped ENNReal

variable {N t r L A M j : ℕ} {c : Site} {z : ℤ}
local notation "G" => freeGraph betaChi_pos.le (box N)

theorem confine (p : Projection L) (hj : M ≤ 10*2^j)
    (ha : L*2^j ≤ A) (hc : ∀ y ∈ box M, c+y ∈ box N)
    (a b : ↥(box N)) (η K : ℝ)
    (he : ∀ q, Thermal.Length.Linear.Clear (N := N) q c M →
      sample q a b (touch c r) ≤ ENNReal.ofReal η * ENNReal.ofReal (response G q a b) +
        ENNReal.ofReal K * sample q a b (tight z t)ᶜ) :
    sample 1 a b (touch c r ∩ confined z c A) ≤
      4 * (ENNReal.ofReal η * sample 1 a b (confined z c A) +
        ENNReal.ofReal K * sample 1 a b ((tight z t)ᶜ ∩ confined z c A)) := by
  let S := Finset.univ.filter (fun x : ↥(box N) => x.val 0 = z ∧ x.val-c ∉ box A)
  have hv : (confined z c A : Set (Finset ↥(box N))) = avoid S := by
    ext s
    change (∀ u ∈ s, u.val 0 = z → u.val-c ∈ box A) ↔ Disjoint s S
    rw [Finset.disjoint_left]
    refine ⟨fun h u hu hs => ?_,fun h u hu hz => ?_⟩
    · obtain ⟨_,hz,hm⟩ := Finset.mem_filter.mp hs
      exact hm (h u hu hz)
    by_contra hn
    exact h hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz,hn⟩)
  rw [hv]
  refine protect p j c a b _ _ S ?_ η K ?_
  · intro x hx hm
    exact (Finset.mem_filter.mp hx).2.2
      (Critical.Cut.box_subset ha (Critical.mem_box_norm.mpr (around_mem.mp hm)))
  intro q hq hu hi
  exact he q ⟨hq,hu,hc,fun x hx => hi x (around_mem.mpr
    (Critical.mem_box_norm.mp (Critical.Cut.box_subset hj hx)))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return
