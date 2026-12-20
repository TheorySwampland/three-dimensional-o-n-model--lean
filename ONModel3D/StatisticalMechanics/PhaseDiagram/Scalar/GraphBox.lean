module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Graph
public import ONModel3D.StatisticalMechanics.Translation
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Orientation
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! Opening every interior bond connects a translated box, as used in
continuity/scalar-phase §4.2 and scalar-variance/finite.md. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

/-- Clip each coordinate to the box. A positive unit step becomes either
a positive unit step or a stationary step of the clipped path. -/
theorem move_box_induced_connected (G : SimpleGraph Site) (r : ℕ) (c : Site)
    (h : ∀ u ∈ move c (box r), ∀ d : Fin 3, u + Pi.single d 1 ∈ move c (box r) →
      G.Adj u (u + Pi.single d 1)) : (G.induce (move c (box r) : Set Site)).Connected := by
  let D := (move c (box r) : Set Site)
  let clip (x : Site) : Site := fun i => max (-(r : ℤ)) (min (r : ℤ) (x i))
  have hc (x : Site) : clip x ∈ box r := by
    rw [Pressure.box_mem_iff]
    intro i
    unfold clip
    omega
  let q (x : Site) : ↥D := ⟨c + clip x, (mem_move _ _).mpr (hc x)⟩
  have hs : Function.Surjective q := by
    intro y
    obtain ⟨v, hv, he⟩ := Finset.mem_map.mp y.property
    have e : clip v = v := by
      funext i
      have := (Pressure.box_mem_iff _ _).mp hv i
      unfold clip
      omega
    exact ⟨v, Subtype.ext ((congrArg (c + ·) e).trans he)⟩
  let T := G.induce D
  let f (x : Site) := T.connectedComponentMk (q x)
  have step (x : Site) (i : Fin 3) : f (x + Pi.single i 1) = f x := by
    have hsame (j : Fin 3) (hj : j ≠ i) : clip (x + Pi.single i 1) j = clip x j := by
      simp [clip, hj]
    have hi : clip (x + Pi.single i 1) i = clip x i ∨
        clip (x + Pi.single i 1) i = clip x i + 1 := by
      simp only [clip, Pi.add_apply, Pi.single_eq_same]
      omega
    rcases hi with hi | hi
    · have he : clip (x + Pi.single i 1) = clip x := by
        funext j
        exact if hj : j = i then hj.symm ▸ hi else hsame j hj
      exact congrArg T.connectedComponentMk (Subtype.ext (congrArg (c + ·) he))
    · have he : clip (x + Pi.single i 1) = clip x + Pi.single i 1 := by
        funext j
        by_cases hj : j = i
        · subst j
          rwa [Pi.add_apply, Pi.single_eq_same]
        · rw [hsame j hj, Pi.add_apply, Pi.single_eq_of_ne hj, add_zero]
      have hq : (q (x + Pi.single i 1)).val = (q x).val + Pi.single i 1 :=
        (congrArg (c + ·) he).trans (add_assoc _ _ _).symm
      apply SimpleGraph.ConnectedComponent.sound
      apply SimpleGraph.Reachable.symm
      apply SimpleGraph.Adj.reachable
      change G.Adj (q x).val (q (x + Pi.single i 1)).val
      rw [hq]
      exact h _ (q x).property i (hq ▸ (q (x + Pi.single i 1)).property)
  refine T.connected_iff_exists_forall_reachable.mpr ⟨q 0, fun v => ?_⟩
  obtain ⟨y, rfl⟩ := hs v
  exact SimpleGraph.ConnectedComponent.exact (constant_of_add_step f step y).symm

theorem move_box_connected (G : SimpleGraph Site) (r : ℕ) (c : Site)
    (h : ∀ u ∈ move c (box r), ∀ d : Fin 3, u + Pi.single d 1 ∈ move c (box r) →
      G.Adj u (u + Pi.single d 1)) :
    ∀ u ∈ move c (box r), ∀ v ∈ move c (box r), G.Reachable u v := by
  intro u hu v hv
  exact ((move_box_induced_connected G r c h).preconnected ⟨u, hu⟩ ⟨v, hv⟩).map
    (SimpleGraph.Embedding.induce _).toHom

theorem graph_box_connected {s : Set LatticeBond} {r : ℕ}
    (h : ∀ e : LatticeBond, e.1 ∈ box r → target e ∈ box r → e ∈ s) :
    ((graph s).induce (box r : Set Site)).Connected := by
  have he : move 0 (box r) = box r := by
    ext x
    simpa only [zero_add] using (mem_move (Λ := box r) 0 x)
  rw [← he]
  refine move_box_induced_connected _ _ _ ?_
  rw [he]
  intro u hu i hi
  exact (graph_mem_iff (e := (u, i))).mpr (h _ hu hi)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
