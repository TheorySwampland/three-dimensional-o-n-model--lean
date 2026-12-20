module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactPermutation

/-! Remove the pair restrictions one at a time. The compact support
can only shrink under the exterior cutoff. Previously excluded
coincidences do not return, even at intersections of diagonals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom Set
open ConstructiveQFT.Model.Ising3D.ScalingLimit (rotationTestCLM)
open scoped Topology

variable {N : ℕ+} {n : ℕ}

theorem pairCut_exterior_subset (s : ℕ) (i j : Fin n) (f : Test 2 n) :
    tsupport ⇑(f - pairCut s i j f) ⊆ tsupport ⇑f := by
  refine closure_mono fun x hx => ?_
  intro h
  apply hx
  rw [sub_apply,pairCut_apply,h,mul_zero,sub_zero]

theorem pairCut_exterior_ne (s : ℕ) (i j : Fin n) (f : Test 2 n) {x : Config 2 n}
    (hx : x ∈ tsupport ⇑(f - pairCut s i j f)) : x i ≠ x j := by
  intro he
  have ht : Tendsto (fun y : Config 2 n => y j - y i) (𝓝 x) (𝓝 0) := by
    simpa only [he,sub_self] using
      (show Continuous fun y : Config 2 n => y j - y i from
        (continuous_apply j).sub (continuous_apply i)).tendsto x
  obtain ⟨y,hy,h1⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually
    (ht.eventually (radialWindow_near_zero s))).exists
  apply hy
  rw [sub_apply,pairCut_apply,h1,one_mul,sub_self]

/-- Only the restriction of the rotation identity away from every
coincidence is required. Each local defect tends to zero with its own
parameter while the other cutoffs stay fixed. -/
theorem rotation_of_contact_limit (M : MomentFamily N) (l : Fin n → Fin N)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1)
    (hsep : ∀ f : Test 2 n, HasCompactSupport ⇑f →
      Disjoint (tsupport ⇑f) (coincidenceLocus 2 n) → M n l (rotationTestCLM Q hQ f) = M n l f)
    (hcut : ∀ i j : Fin n, i ≠ j → ∀ f : Test 2 n,
      Tendsto (fun s => contactDefect M l Q hQ i j s f) atTop (𝓝 0))
    (f : Test 2 n) (hf : HasCompactSupport ⇑f) : M n l (rotationTestCLM Q hQ f) = M n l f := by
  have hall (S : Finset (Fin n × Fin n)) (hS : ∀ p ∈ S, p.1 ≠ p.2)
      (t : Test 2 n) (hk : HasCompactSupport ⇑t)
      (hs : ∀ x ∈ tsupport ⇑t, ∀ i j, i ≠ j → x i = x j → (i,j) ∈ S) :
      M n l (rotationTestCLM Q hQ t) = M n l t := by
    induction S using Finset.induction_on generalizing t with
    | empty =>
      apply hsep t hk
      rw [Set.disjoint_left]
      rintro x hx ⟨i,j,hij,he⟩
      exact Finset.notMem_empty _ (hs x hx i j hij he)
    | @insert p S _ ih =>
      have hij := hS p (Finset.mem_insert_self _ _)
      have hrest (q) (hq : q ∈ S) := hS q (Finset.mem_insert_of_mem hq)
      have he (s) : contactDefect M l Q hQ p.1 p.2 s t =
          M n l (rotationTestCLM Q hQ t) - M n l t := by
        have hsub := pairCut_exterior_subset s p.1 p.2 t
        have hh := ih hrest (t - pairCut s p.1 p.2 t)
          (hk.of_isClosed_subset (isClosed_tsupport _) hsub) (by
            intro x hx i j hij' he
            rcases Finset.mem_insert.mp (hs x (hsub hx) i j hij' he) with h | h
            · subst p
              exact (pairCut_exterior_ne s i j t hx he).elim
            · exact h)
        rw [map_sub,map_sub,map_sub] at hh
        rw [contactDefect_apply]
        linear_combination -hh
      have hl := hcut p.1 p.2 hij t
      simp_rw [he] at hl
      exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hl)
  refine hall (Finset.univ.filter fun p => p.1 ≠ p.2)
    (fun _ h => (Finset.mem_filter.mp h).2) f hf ?_
  intro x hx i j hij _
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
