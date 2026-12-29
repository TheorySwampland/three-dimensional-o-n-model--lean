module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Grid.Section.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Grid.Section.Crossing
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex

/-! If the vertices of an ordinary word all avoid the mesh
neighbourhood of the separator, each step can be joined inside the
ambient ball while avoiding the separator. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Grid.Section

open Critical QFTInfra.Foundation Metric
open NonGaussian.Bridge (ordinary ordinary_ends freeGraph)
open NonGaussian.Threshold (betaChi_pos)

theorem hit {A B K : Set (Point 2)} {R : ℝ} (_hK : IsCompact K)
    (h : ∀ x ∈ A, ∀ y ∈ B, ¬JoinedIn (closedBall 0 R \ K) x y)
    {a : Spacing} {Λ : Finset Site} {x y : ↥Λ} {w : List ↥Λ}
    (hx : location a x.val ∈ A) (hy : location a y.val ∈ B)
    (hw : ordinary (freeGraph betaChi_pos.le Λ) 1 x y w ≠ 0)
    (hb : ∀ u ∈ w, ‖location a u.val‖ ≤ R) :
    ∃ u ∈ w, ∃ p ∈ K, dist (location a u.val) p ≤ a.val := by
  by_contra! hn
  let C := closedBall (0 : Point 2) R
  let P := JoinedIn (C \ K) (location a x.val)
  have ha (u) (hu : u ∈ w) : location a u.val ∈ C :=
    mem_closedBall.mpr (by rw [dist_zero_right]; exact hb u hu)
  have hm := List.mem_of_head? (ordinary_ends _ _ hw).1
  have hp : P (location a x.val) := JoinedIn.refl ⟨ha x hm,fun hh =>
    (hn x hm _ hh).not_ge ((dist_self _).trans_le a.property.le)⟩
  obtain ⟨i,hi,j,hj,hi',hj',hd⟩ := crossing P hp (h _ hx _ hy) hw
  let T := C ∩ closedBall (location a j.val) a.val
  have hc : Convex ℝ T := (convex_closedBall _ _).inter (convex_closedBall _ _)
  have ht : T ⊆ C \ K := fun p h => ⟨h.1,fun hk =>
    (hn j hj p hk).not_ge ((dist_comm ..).trans_le (mem_closedBall.mp h.2))⟩
  have h₁ : location a i.val ∈ T := ⟨ha i hi,mem_closedBall.mpr hd.le⟩
  have h₂ : location a j.val ∈ T := ⟨ha j hj,mem_closedBall_self a.property.le⟩
  exact hj' (hi'.trans (((hc.isPathConnected ⟨_,h₁⟩).joinedIn _ h₁ _ h₂).mono ht))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Grid.Section
