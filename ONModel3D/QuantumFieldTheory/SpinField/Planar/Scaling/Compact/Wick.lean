module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Definition

/-!
# Product tests against the Wick comparison kernel

Absorb each test into the pair containing its label. Splitting off that pair
is a volume-preserving change of variables, so Fubini applies recursively
even if the supports of the tests overlap.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact

open Critical Collision NonGaussian.Pairing QFTInfra.Foundation MeasureTheory Finset

variable {ι : Type} [LinearOrder ι]

private theorem pairSum_mul_prod (C : ι → ι → ℝ) (w : ι → ℝ) (s : Finset ι) :
    pairSum C s * ∏ i ∈ s, w i = pairSum (fun i j => C i j * w i * w j) s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    have hi := s.min'_mem hs
    rw [pairSum_step _ hi s.min'_le, pairSum_step _ hi s.min'_le, sum_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [← ih _ (erase_pair_ssubset hi j), ← mul_prod_erase s w hi,
      ← mul_prod_erase _ w hj]
    ring

private theorem integral_pair_mul {s : Finset ι} {i j : ι} (hi : i ∈ s) (hj : j ∈ s.erase i)
    {A : Point 2 × Point 2 → ℝ} {B : (↥((s.erase i).erase j) → Point 2) → ℝ}
    (hA : Integrable A) (hB : Integrable B) :
    let F := fun x : ↥s → Point 2 =>
      A (x ⟨i, hi⟩, x ⟨j, mem_of_mem_erase hj⟩) *
        B (fun k => x ⟨k.val, (erase_pair_ssubset hi j).1 k.property⟩)
    Integrable F ∧ (∫ x, F x) = (∫ y, A y) * ∫ z, B z := by
  let t := (s.erase i).erase j
  let e : Fin 2 ⊕ ↥t → ↥s := Sum.elim ![⟨i, hi⟩, ⟨j, mem_of_mem_erase hj⟩]
    (fun k => ⟨k.val, (erase_pair_ssubset hi j).1 k.property⟩)
  have he : Function.Bijective e := by
    apply (Fintype.bijective_iff_surjective_and_card e).mpr
    constructor
    · rintro ⟨k, hk⟩
      by_cases hki : k = i
      · subst k
        exact ⟨.inl 0, rfl⟩
      by_cases hkj : k = j
      · subst k
        exact ⟨.inl 1, rfl⟩
      exact ⟨.inr ⟨k, mem_erase.mpr ⟨hkj, mem_erase.mpr ⟨hki, hk⟩⟩⟩, rfl⟩
    · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe]
      have := card_erase_add_one hi
      have := card_erase_add_one hj
      unfold t
      omega
  let T : (↥s → Point 2) ≃ᵐ (Fin 2 → Point 2) × (↥t → Point 2) :=
    (MeasurableEquiv.arrowCongr' (Equiv.ofBijective e he).symm
      (MeasurableEquiv.refl (Point 2))).trans (MeasurableEquiv.sumPiEquivProdPi _)
  have hT : MeasurePreserving T volume volume :=
    (volume_preserving_arrowCongr' (Equiv.ofBijective e he).symm
      (MeasurableEquiv.refl (Point 2)) (MeasurePreserving.id volume)).trans
      (volume_measurePreserving_sumPiEquivProdPi (fun _ => Point 2))
  let A' := fun x : Fin 2 → Point 2 => A (x 0, x 1)
  have hP := volume_preserving_piFinTwo (fun _ => Point 2)
  have hA' : Integrable A' := (hP.integrable_comp hA.aestronglyMeasurable).mpr hA
  have hAB := hA'.mul_prod hB
  exact ⟨(hT.integrable_comp hAB.aestronglyMeasurable).mpr hAB,
    (hT.integral_comp' (fun y => A' y.1 * B y.2)).trans
      ((integral_prod_mul A' B).trans (congrArg (· * ∫ z, B z) (hP.integral_comp' A)))⟩

/- Only the slots in the current set enter the contraction. -/
private def slot {s : Finset ι} (x : ↥s → Point 2) (i : ι) : Point 2 :=
  if hi : i ∈ s then x ⟨i, hi⟩ else 0

private theorem slot_mem {s : Finset ι} (x : ↥s → Point 2) {i : ι} (hi : i ∈ s) :
    slot x i = x ⟨i, hi⟩ := dite_eq_left hi

private theorem integral_pairSum_aux (A : ι → ι → Point 2 × Point 2 → ℝ)
    (hA : ∀ i j, Integrable (A i j)) (s : Finset ι) :
    let W := fun x : ↥s → Point 2 => pairSum (fun i j => A i j (slot x i, slot x j)) s
    Integrable W ∧ (∫ x, W x) = pairSum (fun i j => ∫ y, A i j y) s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp only [pairSum_empty]
      rw [volume_pi, Measure.pi_of_empty _ (fun _ => 0)]
      exact ⟨integrable_const _, by simp⟩
    let i := s.min' hs
    have hi : i ∈ s := s.min'_mem hs
    let term := fun j (x : ↥s → Point 2) => A i j (slot x i, slot x j) *
      pairSum (fun a b => A a b (slot x a, slot x b)) ((s.erase i).erase j)
    have step (j : ι) (hj : j ∈ s.erase i) :
        Integrable (term j) ∧ (∫ x, term j x) = (∫ y, A i j y) *
          pairSum (fun a b => ∫ y, A a b y) ((s.erase i).erase j) := by
      have ht := erase_pair_ssubset hi j
      let t := (s.erase i).erase j
      let B := fun y : ↥t → Point 2 => pairSum (fun a b => A a b (slot y a, slot y b)) t
      have hB := ih t ht
      have he : term j = fun x : ↥s → Point 2 =>
          A i j (x ⟨i, hi⟩, x ⟨j, mem_of_mem_erase hj⟩) *
            B (fun k => x ⟨k.val, ht.1 k.property⟩) := by
        funext x
        dsimp only [term, B]
        rw [slot_mem x hi, slot_mem x (mem_of_mem_erase hj)]
        congr 1
        refine pairSum_congr t fun a ha b hb => ?_
        rw [slot_mem x (ht.1 ha), slot_mem x (ht.1 hb), slot_mem _ ha, slot_mem _ hb]
      rw [he]
      have hp := integral_pair_mul hi hj (hA i j) hB.1
      exact ⟨hp.1, hp.2.trans (congrArg ((∫ y, A i j y) * ·) hB.2)⟩
    simp only [pairSum_step _ hi s.min'_le]
    have ht := fun j hj => (step j hj).1
    exact ⟨integrable_finsetSum _ ht, (integral_finsetSum _ ht).trans
      (sum_congr rfl fun j hj => (step j hj).2)⟩

private theorem integral_pairSum [Fintype ι] (A : ι → ι → Point 2 × Point 2 → ℝ)
    (hA : ∀ i j, Integrable (A i j)) :
    let W := fun x : ι → Point 2 => pairSum (fun i j => A i j (x i, x j)) univ
    Integrable W ∧ (∫ x, W x) = pairSum (fun i j => ∫ y, A i j y) univ := by
  let e : ↥(univ : Finset ι) ≃ ι := Equiv.subtypeUnivEquiv mem_univ
  let T := MeasurableEquiv.arrowCongr' e.symm (MeasurableEquiv.refl (Point 2))
  have hT : MeasurePreserving T volume volume :=
    volume_preserving_arrowCongr' e.symm (MeasurableEquiv.refl (Point 2))
      (MeasurePreserving.id volume)
  let V := fun x : ↥(univ : Finset ι) → Point 2 =>
    pairSum (fun i j => A i j (slot x i, slot x j)) univ
  have he (x : ι → Point 2) :
      pairSum (fun i j => A i j (x i, x j)) univ = V (T x) := by
    refine pairSum_congr _ fun i hi j hj => ?_
    rw [slot_mem _ hi, slot_mem _ hj]
    rfl
  have hV := integral_pairSum_aux A hA univ
  simp only [he]
  exact ⟨(hT.integrable_comp hV.1.aestronglyMeasurable).mpr hV.1,
    (hT.integral_comp' V).trans hV.2⟩

/-- Integrating the Wick comparison density against an arbitrary product of
real tests contracts their two-point integrals, with all color constraints. -/
theorem wick_density {n : ℕ} (Δ : ℝ) (l : Fin n → Fin 2) (f : Fin n → RealTest)
    (ha : ∀ u v : RealTest, Integrable (fun x : Point 2 × Point 2 =>
      powerKernel Δ x.1 x.2 * u x.1 * v x.2)) :
    let W := fun x : Config 2 n =>
      pairSum (sameColor l (fun i j => powerKernel Δ (x i) (x j))) univ * ∏ i, f i (x i)
    Integrable W ∧ (∫ x, W x) = pairSum (sameColor l (fun i j =>
      ∫ x : Point 2 × Point 2, powerKernel Δ x.1 x.2 * f i x.1 * f j x.2)) univ := by
  let A := fun i j (x : Point 2 × Point 2) =>
    if l i = l j then powerKernel Δ x.1 x.2 * f i x.1 * f j x.2 else 0
  have hA (i j : Fin n) : Integrable (A i j) := by
    by_cases h : l i = l j
    · simpa only [A, h, ite_true] using ha (f i) (f j)
    · simp [A, h]
  have he (x : Config 2 n) :
      pairSum (sameColor l (fun i j => powerKernel Δ (x i) (x j))) univ *
          ∏ i, f i (x i) = pairSum (fun i j => A i j (x i, x j)) univ := by
    rw [pairSum_mul_prod _ (fun i => f i (x i))]
    refine pairSum_congr _ fun i _ j _ => ?_
    by_cases h : l i = l j <;> simp [sameColor, A, h]
  simp only [he]
  have hp := integral_pairSum A hA
  refine ⟨hp.1, hp.2.trans (pairSum_congr _ fun i _ j _ => ?_)⟩
  by_cases h : l i = l j <;> simp [sameColor, A, h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact
end
