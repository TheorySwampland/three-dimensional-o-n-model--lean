module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Strip

/-! Reindex the sign of each representative while preserving both boundary weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm

open StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist MeasureTheory
open Critical.AxialComparison
open Stress.Fixed.Gap.Arm.Uncolored

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  {S T I O : Finset V} {x y : E → V} {J : E → ℝ} {f g : V → V} {a b : V → Circle}

private def mark (a : V → Circle) (i : V) := (adjustSign (XY.im (a i))).symm true

private theorem marked_sum (ha : Compatible I f a) (i : V) (F : (V → Circle) → ℝ)
    (h : ∀ u v, (∀ k ∈ I, u k = v k) → F u = F v) :
    (∑ r : V → Bool with r i = true, F (flip f r a)) =
      ∑ r : V → Bool with r i = mark a i, F (orient f a r) := by
  let e : Equiv.Perm (V → Bool) := Equiv.piCongrRight fun k => adjustSign (XY.im (a k))
  rw [Finset.sum_filter, Finset.sum_filter]
  symm
  refine Fintype.sum_equiv e _ _ fun r => ?_
  have he : r i = mark a i ↔ e r i = true :=
    (adjustSign (XY.im (a i))).eq_symm_apply
  by_cases hr : e r i = true
  · rw [ite_eq_left (he.mpr hr), ite_eq_left hr]
    refine h _ _ fun k hk => ?_
    apply Circle.ext
    apply Complex.ext
    · change XY.re (orient f a r k) = XY.re (flip f (e r) a k)
      simp only [orient, Stress.Fixed.Gap.Arm.Uncolored.flip, re_reflect, re_positive]
    · change XY.im (orient f a r k) = XY.im (flip f (e r) a k)
      simp only [orient, Stress.Fixed.Gap.Arm.Uncolored.flip, im_reflect, im_positive]
      rw [adjustSign_apply, ha k hk]
      rfl
  rw [ite_eq_right (mt he.mp hr), ite_eq_right hr]

private theorem even_left (h : Boundary S x y J I) (hs : Separate S T x y J)
    (b : V → Circle) {u v : V → Circle} (hu : ∀ k ∈ I, u k = v k) :
    Affinity.even S T (graphWeight x y (outside (S ∪ T) x y J)) u b =
      Affinity.even S T (graphWeight x y (outside (S ∪ T) x y J)) v b := by
  have h' : Boundary S x y (outside T x y J) I := by
    intro e he
    exact h e (fun hz => he (by simp [outside, hz]))
  rw [Finset.union_comm S T, ← outside_both hs.symm, even_eq, even_eq,
    h'.pair hu, h'.pair hu]

private theorem both_sums (hd : Disjoint S T) (hs : Separate S T x y J)
    (hI : Boundary S x y J I) (hO : Boundary T x y J O)
    (ha : Compatible I f a) (hb : Compatible O g b) (i j : V) (z : Circle) :
    let W := graphWeight x y (outside (S ∪ T) x y J)
    (∑ r : V → Bool with r i = true, ∑ s : V → Bool with s j = true,
      Affinity.even S T W (flip f r a) (Affinity.spin z (flip g s b))) =
    ∑ r : V → Bool with r i = mark a i, ∑ s : V → Bool with s j = mark b j,
      Affinity.even S T W (orient f a r) (Affinity.spin z (orient g b s)) := by
  intro W
  refine (marked_sum ha i (fun a' => ∑ s : V → Bool with s j = true,
    Affinity.even S T W a' (Affinity.spin z (flip g s b))) ?_).trans ?_
  · intro u v huv
    exact Finset.sum_congr rfl fun _ _ => even_left hI hs _ huv
  refine Finset.sum_congr rfl fun r _ => ?_
  refine marked_sum hb j (fun b' => Affinity.even S T W (orient f a r) (Affinity.spin z b')) ?_
  intro u v huv
  unfold W
  rw [even_swap hd, even_swap hd, Finset.union_comm S T]
  exact even_left hO hs.symm _ fun k hk => congrArg (z * ·) (huv k hk)

theorem normalize {δ : ℝ} (h : Marked δ) : Tagged.Control δ := by
  intro V E _ _ _ S T I O x y J f g i j hd hs hJ hI hO ho ho' hc hc' hf hg hi hj a b ha hb z
  dsimp only
  rw [both_sums hd hs hI hO ha hb i j z,
    marked_sum ha i (pinned S (graphWeight x y (outside S x y J))) (fun _ _ => hI.pin),
    marked_sum hb j (pinned T (graphWeight x y (outside T x y J))) (fun _ _ => hO.pin)]
  exact h hd hs hJ ho ho' hc hc' hf hg hi hj a b z (mark a i) (mark b j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm
end
