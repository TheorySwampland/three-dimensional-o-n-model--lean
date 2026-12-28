module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Collision.Rotation

/-!
# Compatibility on a punctured annulus

Only the defects of the two weak divergence equations must vanish.
The moments of the three finite packets can be unbounded individually.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Collision

open Filter
open scoped Topology

variable {α : Type*} {p : Filter α} {A D : α → Coefficient} {M : Tensor}

def Small (p : Filter α) (f : α → ℝ) := Tendsto f p (𝓝 0)

variable {f g : α → ℝ}

theorem Small.sub (hf : Small p f) (hg : Small p g) :
    Small p (fun t => f t - g t) := by
  simpa only [Small,sub_zero] using (Tendsto.sub hf hg)

theorem Small.add (hf : Small p f) (hg : Small p g) :
    Small p (fun t => f t + g t) := by
  simpa only [Small,add_zero] using (Tendsto.add hf hg)

theorem Small.congr (hf : Small p f) (he : ∀ t, f t = g t) : Small p g :=
  (show Tendsto f p (𝓝 0) from hf).congr he

/-- Cycle the two adjacent transpositions. The sum of the three
antisymmetry defects and three symmetry defects controls each entry. -/
theorem small_of_swaps {ι : Type*} (F : ι → ι → ι → α → ℝ)
    (ha : ∀ i j k, Small p (fun t => F i j k t + F j i k t))
    (hs : ∀ i j k, Small p (fun t => F i j k t - F i k j t))
    (i j k : ι) : Small p (F i j k) := by
  have h := (((((ha i j k).sub (hs j i k)).sub (ha j k i)).add
    (hs k j i)).add (ha k i j)).sub (hs i k j)
  unfold Small at h
  have h' := h.div_const 2
  rw [zero_div] at h'
  exact h'.congr (fun t => by ring)

structure Annular (p : Filter α) (A D : α → Coefficient) : Prop where
  left : ∀ t, SymmetricTail (A t)
  right : ∀ t, SymmetricTail (D t)
  balance : ∀ a j k l, Small p (fun t =>
    A t a j k l + A t k j a l - (D t a l k j + D t k l a j))
  passive : ∀ R : Tensor, R.transpose = -R → ∀ k l, Small p (fun t => rotation (D t) R k l)

theorem Annular.difference (h : Annular p A D) (a j k l : Fin 3) :
    Small p (fun t => A t a j k l - D t k l a j) := by
  refine small_of_swaps (fun u v w t => A t u j v w - D t v w u j) ?_ ?_ a k l
  · intro u v w
    exact (h.balance u j v w).congr (fun _ => by ring)
  · intro u v w
    refine (h.passive (turn v w) (turn_skew v w) u j).congr ?_
    intro t
    rw [rotation_turn, h.left t u j v w]
    ring

theorem Annular.swap (h : Annular p A D) (a j k l : Fin 3) :
    Small p (fun t => A t a j k l - A t j a k l) := by
  refine ((h.difference a j k l).sub (h.difference j a k l)).congr ?_
  intro t
  rw [h.right t k l a j]
  ring

theorem Annular.active (h : Annular p A D) {R : Tensor}
    (hR : R.transpose = -R) (k l : Fin 3) :
    Small p (fun t => rotation (A t) R k l) := by
  let D' (t : α) : Coefficient := fun a j k l => D t k l a j
  have hD' (t : α) : SymmetricHead (D' t) := fun a j k l => h.right t k l a j
  have he (t : α) : rotation (A t) R k l =
      ∑ a, ∑ j, R j a * (A t a j k l - D t k l a j) := by
    rw [← sub_zero (rotation _ _ _ _), ← (hD' t).rotation_zero hR k l]
    simp only [rotation, D', mul_sub, Finset.sum_sub_distrib]
  simp_rw [he]
  have ht (a j : Fin 3) : Tendsto (fun t => R j a * (A t a j k l - D t k l a j))
      p (𝓝 (R j a * 0)) := Tendsto.const_mul (R j a) (h.difference a j k l)
  simpa [Small] using tendsto_finsetSum Finset.univ (fun a _ =>
    tendsto_finsetSum Finset.univ (fun j _ => ht a j))

theorem Annular.zero [p.NeBot] (h : Annular p A D) (hm : M.IsSymm) (ht : M.trace = 0)
    (hr : ∀ R : Tensor, R.transpose = -R → ∀ k l,
      Tendsto (fun t => rotation (A t) R k l) p (𝓝 ((M * R - R * M) k l))) : M = 0 := by
  refine zero_of_commutes hm ht fun R hR => ?_
  rw [← sub_eq_zero]
  ext k l
  exact tendsto_nhds_unique (hr R hR k l) (h.active hR k l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Collision
end
