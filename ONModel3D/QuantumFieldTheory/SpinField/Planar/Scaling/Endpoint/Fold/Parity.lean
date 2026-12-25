module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Definition

/-! An odd center charge cancels under a simultaneous sign change
of the two folded angles. Every surviving charge factors through squaring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold

open MeasureTheory StatisticalMechanics.PhaseDiagram XY NonGaussian.Bridge

variable {I E : Type}

private theorem square_charge (p : XY.Charge I)
    (hp : ∀ z : I → Circle, z ^ 2 = 1 → p z = 1) :
    ∃ q : XY.Charge I, p = q ^ 2 := by
  have hs : Function.Surjective (fun z : I → Circle => z ^ 2) := by
    intro y
    choose w hw using fun i => XY.exists_square_root (y i)
    exact ⟨w, (sq w).trans (funext hw)⟩
  have hc : Continuous (fun z : I → Circle => z ^ 2) := continuous_id.pow 2
  have hq := hc.isClosedMap.isQuotientMap hc hs
  choose root hroot using fun x => hs x
  change ∀ x, root x ^ 2 = x at hroot
  let f (z : I → Circle) := p (root z)
  have hf (z : I → Circle) : f (z ^ 2) = p z := by
    apply div_eq_one.mp
    unfold f
    rw [← map_div]
    exact hp _ (by rw [div_pow, hroot, div_self'])
  let q : XY.Charge I :=
    { toFun := f
      map_one' := by simpa only [one_pow, map_one] using hf 1
      map_mul' := by
        intro x y
        obtain ⟨u, rfl⟩ := hs x
        obtain ⟨v, rfl⟩ := hs y
        rw [← mul_pow, hf, hf, hf, map_mul]
      continuous_toFun := by
        apply hq.continuous_iff.mpr
        rw [show f ∘ (fun z : I → Circle => z ^ 2) = p from funext hf]
        exact map_continuous p }
  refine ⟨q, ContinuousMonoidHom.ext fun z => ?_⟩
  rw [ContinuousMonoidHom.pow_apply, ← map_pow]
  exact (hf z).symm

private theorem sign_of_square {z : Circle} (h : z ^ 2 = 1) : z = 1 ∨ z = -1 := by
  have hc : (z : ℂ) ^ 2 = 1 := by rw [← Circle.coe_pow, h, Circle.coe_one]
  rcases sq_eq_one_iff.mp hc with he | he
  · exact .inl (Circle.ext (he.trans Circle.coe_one.symm))
  · exact .inr (Circle.ext (by rw [Circle.coe_neg, Circle.coe_one, he]))

private theorem cost_sign [Fintype E] (g : Graph I E) (c : ℝ) (P : Pay I)
    (r : I → ℝ) (z : Sample I) {s : I → Circle} (hs : s ^ 2 = 1) :
    cost g c P (s * z.1) (first r ((s, s) * z)) (second r ((s, s) * z)) =
      cost g c P z.1 (first r z) (second r z) := by
  have h (i : I) : s i = 1 ∨ s i = -1 := sign_of_square (congrFun hs i)
  have hneg (w : Circle) : re (-w) = -re w := by simp [re]
  have hneg' (w : Circle) : im (-w) = -im w := by simp [im]
  have hsig : signal (s * z.1) (second r ((s, s) * z)) = signal z.1 (second r z) := by
    funext i j
    rcases h i with hi | hi <;> rcases h j with hj | hj <;>
      simp [signal, second, hi, hj, neg_div, div_neg, hneg, hneg']
  have he : energy g (s * z.1) (first r ((s, s) * z)) (second r ((s, s) * z)) =
      energy g z.1 (first r z) (second r z) := by
    apply Finset.sum_congr rfl
    intro e _
    rcases h (g.left e) with hi | hi <;> rcases h (g.right e) with hj | hj <;>
      simp [first, second, hi, hj, neg_div, div_neg, hneg, hneg'] <;> ring
  rw [cost, cost, hsig, he]

/-- Only center characters descending to the two independent layers
can contribute to the empty-word integral. -/
theorem square_or_zero [Fintype I] [Fintype E] (g : Graph I E) (c : ℝ) (P : Pay I)
    (r : I → ℝ) (p : XY.Charge I) :
    (∃ q : XY.Charge I, p = q ^ 2) ∨ read g c P r p [] = 0 := by
  by_cases hp : ∀ z : I → Circle, z ^ 2 = 1 → p z = 1
  · exact .inl (square_charge p hp)
  right
  obtain ⟨s, hs⟩ := not_forall.mp hp
  obtain ⟨hs, hn⟩ := not_imp.mp hs
  have hsign : p s = -1 :=
    (sign_of_square (by rw [← map_pow, hs, map_one] : p s ^ 2 = 1)).resolve_left hn
  let F (z : Sample I) := re (p z.1) * word (first r z) [] *
    cost g c P z.1 (first r z) (second r z)
  have hF (z : Sample I) : F ((s, s) * z) = -F z := by
    dsimp only [F, Prod.fst_mul]
    rw [cost_sign g c P r z hs, map_mul, hsign]
    simp [word, re]
  apply neg_eq_self.mp
  change -(∫ z, F z ∂(product I).prod (product I)) = (∫ z, F z ∂(product I).prod (product I))
  rw [← integral_neg, ← integral_mul_left_eq_self F (s, s)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => (hF z).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold
end
