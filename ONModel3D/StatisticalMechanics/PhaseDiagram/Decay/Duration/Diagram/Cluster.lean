module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Average

/-! Quantitative convergence of the partial Wick sums for a fixed number of original
labels. Only the numbers of already removed auxiliary vertices enter the induction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram

open Finset

variable {ι : Type} [LinearOrder ι] {V S A : Finset ι} {u : ι}
  {W : ι → ι → ℝ} {H : ι → ℝ} {r K z : ℝ} {d : ℕ}

/-- The auxiliary directions and weights. -/
structure Cluster (W : ι → ι → ℝ) (H : ι → ℝ) (V A : Finset ι) (d : ℕ) (z : ℝ) : Prop where
  disjoint : Disjoint V A
  same : ∀ a ∈ A, ∀ b ∈ A, W a b = 0
  near : ∀ a ∈ V, ∀ b ∈ A, |z * W a b - H a| ≤ 1 / d
  size : A.card ≤ d

omit [LinearOrder ι] in
theorem Cluster.mono {T : Finset ι} (h : Cluster W H V A d z) (hT : T ⊆ A) :
    Cluster W H V T d z :=
  ⟨h.disjoint.mono_right hT, fun _ ha _ hb => h.same _ (hT ha) _ (hT hb),
    fun _ ha _ hb => h.near _ ha _ (hT hb), (card_le_card hT).trans h.size⟩

theorem auxiliary_close (h : Range W H V r K) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (hA : Cluster W H V A d z) (hs : S ⊆ V) (hsize : d + S.card ≤ A.card + V.card) :
    |auxiliary W (z / d) A S - matching W H S| ≤ (price V.card (K * r)) ^ S.card / d := by
  let B := K * r
  have hB : 1 ≤ B := by unfold B; nlinarith [h.large]
  let C := price V.card B
  have hBC : B ≤ C := le_price V.card hB
  have hC := hB.trans hBC
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  induction S using Finset.strongInductionOn generalizing A with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · rw [auxiliary_empty h.symm hA.same, matching_empty, sub_self, abs_zero, card_empty, pow_zero]
      positivity
    let S := T.erase u
    have hu' : u ∉ S := notMem_erase _ _
    have hT : insert u S = T := insert_erase hu
    have hsub : S ⊆ V := (erase_subset _ _).trans hs
    have hS : S ⊂ T := erase_ssubset hu
    have hcard : T.card = S.card + 1 := by rw [← hT, card_insert_of_notMem hu']
    have huV := hs hu
    have hVU := hA.disjoint
    have hsize' : d ≤ A.card + V.card := by omega
    have hB' : |H u| ≤ B := by
      obtain ⟨h1, h2⟩ := h.field u huV
      rwa [abs_of_nonneg (by linarith : 0 ≤ H u)]
    have hM : |matching W H S| ≤ C ^ S.card := by
      rw [abs_of_pos (h.positive hsub)]
      exact (h.product_bounds hsub).2.trans (pow_le_pow_left₀ (by positivity : 0 ≤ B) hBC _)
    have hfirst : |(∑ b ∈ A, z / d * W u b * auxiliary W (z / d) (A.erase b) S) -
        H u * matching W H S| ≤ (B + 2 + V.card * B) * C ^ S.card / d := by
      have hb (b) (hb : b ∈ A) :
          |auxiliary W (z / d) (A.erase b) S - matching W H S| ≤ C ^ S.card / d := by
        refine ih S hS (hA.mono (erase_subset _ _)) hsub ?_
        rw [card_erase_of_mem hb]; omega
      have he := auxiliary_average hd' hB hA.size hsize' hB' hM (hA.near u huV) hb
      simp only [div_mul_eq_mul_div] at he ⊢
      exact he
    have hsecond : |(∑ a ∈ S, W u a * auxiliary W (z / d) A (S.erase a)) -
        ∑ a ∈ S, W u a * matching W H (S.erase a)| ≤ V.card * (C ^ S.card / d) := by
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (C ^ S.card / d)
        fun a ha => ?_).trans ?_)
      · rw [← mul_sub, abs_mul]
        have hw := h.edge u huV a (hsub ha)
        rw [abs_of_nonneg hw.1]
        refine (mul_le_of_le_one_left (abs_nonneg _) hw.2).trans ?_
        have hsc := card_erase_le (a := a) (s := S)
        exact (ih _ ((erase_subset a S).trans_ssubset hS) hA
          ((erase_subset _ _).trans hsub) (by omega)).trans
          (div_le_div_of_nonneg_right (pow_le_pow_right₀ hC hsc) (by positivity))
      · rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (by positivity)
    rw [hcard, ← hT, auxiliary_insert h.symm (hVU.mono_left hsub) hu' (disjoint_left.mp hVU huV),
      matching_insert h.symm H hu', sub_sub_sub_comm]
    refine (abs_sub _ _).trans ((add_le_add hfirst hsecond).trans_eq ?_)
    change _ = C ^ (S.card + 1) / d
    rw [pow_succ']
    conv_rhs => lhs; lhs; unfold C price
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram
end
