module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Option

/-! Auxiliary double labels of the direction `e i` can be dropped at the cost of a factor
`N` each: the squares of all coordinates of a spin add up to one, and in every permutation
the average over the colours is at most `N` times the value of the direction `e i`. This is
used in place of the limit in nullcone/diagram.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open MeasureTheory Set Function
open Graph.Bridge

variable {I E ι : Type} [Fintype I] [Fintype E] [DecidableEq I] [Fintype ι] [LinearOrder ι]
  {N : ℕ+} {i j : Fin N} {u v : E → I} {J : E → ℝ} {S O : Finset ι} {k l : ι}
  {σ τ : Equiv.Perm ι}

/-- The mean of double labels at the sites of `S`. -/
theorem mom_movers (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (x : ι → I) (w : ι → Fin N → ℂ) (S : Finset ι) :
    mom u v J (pairs w x S) 1 = ∑ σ ∈ movers S, lace w w S σ *
      ((tour u v hJ i j x none S σ 1 / (vacancy (graph u v J hJ) i j 1).toReal : ℝ) : ℂ) := by
  have hz : ((vacancy (graph u v J hJ) i j 1).toReal : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (empty_pos h hJ).ne'
  have h1 := ((closed_opened (u := u) (v := v) h hJ x S).1 1 (fun _ => one_pos) le_rfl).2 w
  rw [full] at h1
  refine mul_left_cancel₀ hz (h1.trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  push_cast
  field_simp

theorem tour_ratio_nonneg (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (x : ι → I) (hσ : σ ∈ movers S) :
    0 ≤ tour u v hJ i j x none S σ 1 / (vacancy (graph u v J hJ) i j 1).toReal :=
  div_nonneg (((closed_opened (u := u) (v := v) h hJ x S).1 1 (fun _ => one_pos) le_rfl).1 σ hσ).1
    ENNReal.toReal_nonneg

omit [LinearOrder ι] [Fintype ι] in
theorem lace_null [DecidableEq ι] {f : ι → Fin N → ℝ} (S : Finset ι) (σ : Equiv.Perm ι) :
    lace (fun k => null i (f k)) (fun k => null i (f k)) S σ =
      ((∏ v ∈ S, skew i (f v) (f (σ v)) : ℝ) : ℂ) := by
  simp only [lace, null_dot, Complex.ofReal_prod]

omit [DecidableEq I] in
/-- The squares of the coordinates of one spin add up to one. -/
theorem mom_colours (F : Field I N) (y : I) :
    mom u v J F 1 = ∑ a : Fin N, mom u v J (leg (Pi.single a 1) y ^ 2 * F) 1 := by
  simp only [mom_one]
  rw [← Graph.Source.average_sum _ fun a _ => ?_]
  · refine congrArg _ (funext fun σ => ?_)
    have h2 (a : Fin N) : MvPolynomial.eval (fun p : I × Fin N => ((σ p.1).val p.2 : ℂ))
        (leg (Pi.single a 1) y) = ((σ y).val a : ℂ) := by
      simp only [leg, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Pi.single_apply,
        ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq' Finset.univ a, ite_eq_left (Finset.mem_univ a)]
    simp only [map_mul, map_pow, h2]
    rw [← Finset.sum_mul]
    have h3 : ∑ a, ((σ y).val a) ^ 2 = (1 : ℝ) := by
      have h4 := EuclideanSpace.real_norm_sq_eq (σ y).val
      rw [show ‖(σ y).val‖ = 1 from by simp] at h4
      simpa using h4.symm
    rw [show ∑ a, (((σ y).val a : ℂ)) ^ 2 = ((∑ a, ((σ y).val a) ^ 2 : ℝ) : ℂ) by
      push_cast; rfl, h3, Complex.ofReal_one, one_mul]
  · have h := continuous_mean (leg (Pi.single a 1) y ^ 2 * F : Field I N) 1
    refine h.congr fun σ => congrArg (fun e => MvPolynomial.eval e _) (funext fun p => ?_)
    simp [spot]

omit [DecidableEq I] [LinearOrder ι] [Fintype ι] in
theorem mom_split [DecidableEq ι] (w : ι → Fin N → ℂ) (x : ι → I) (hk : k ∉ S) :
    mom u v J (pairs w x S) 1 =
      ∑ a : Fin N, mom u v J (pairs (update w k (Pi.single a 1)) x (insert k S)) 1 := by
  rw [mom_colours _ (x k)]
  refine Finset.sum_congr rfl fun a _ => congrArg (fun F => mom u v J F 1) ?_
  rw [pairs, pairs, Finset.prod_insert hk, update_self]
  refine congrArg _ (Finset.prod_congr rfl fun l hl => ?_)
  have h' : l ≠ k := fun h => hk (h ▸ hl)
  rw [update_of_ne h']

omit [LinearOrder ι] in
/-- The value of the two steps through a label of the colour `c`. -/
theorem lace_through [DecidableEq ι] (w : ι → Fin N → ℂ) (c : Fin N → ℂ) (hk : k ∉ S) (hl : l ∈ S)
    (hτ : τ ∈ movers S) : ∃ p ∈ S, τ p = l ∧
      lace (update w k c) (update w k c) (insert k S) (Equiv.swap k l * τ) =
        (c ⬝ᵥ w l) * (w p ⬝ᵥ c) * ∏ v ∈ S.erase p, w v ⬝ᵥ w (τ v) := by
  have hp : τ.symm l ∈ S := by
    by_contra h
    have h1 := mem_movers.mp hτ _ h
    rw [Equiv.apply_symm_apply] at h1
    exact h (h1 ▸ hl)
  have hne {v : ι} (hv : v ∈ S) : v ≠ k := fun h => hk (h ▸ hv)
  refine ⟨τ.symm l, hp, τ.apply_symm_apply l, ?_⟩
  have h1 := lace_step (update w k c) c hk hl hτ
  rw [update_idem, update_self, update_of_ne (hne hl)] at h1
  rw [h1, mul_assoc, lace, ← Finset.mul_prod_erase S _ hp, Equiv.apply_symm_apply, update_self,
    update_of_ne (hne hp)]
  refine congrArg _ (congrArg _ (Finset.prod_congr rfl fun v hv => ?_))
  have hvS := Finset.mem_of_mem_erase hv
  have h2 : τ v ≠ l := fun h => Finset.ne_of_mem_erase hv (τ.injective
    (h.trans (τ.apply_symm_apply l).symm))
  rw [update_of_ne h2, update_of_ne (hne hvS), update_of_ne (hne (mover_mem hτ hvS))]

omit [LinearOrder ι] in
theorem lace_colour [DecidableEq ι] (hN : 2 ≤ N.val) {f : ι → Fin N → ℝ}
    (hf : ∀ k, ∑ a ∈ Finset.univ.erase i, f k a ^ 2 ≤ 1) (hk : k ∉ S) (h0 : f k = 0)
    (hσ : σ ∈ movers (insert k S)) : ∃ A B : ℝ, A ≤ N * B ∧
      ∑ a : Fin N, lace (update (fun k => null i (f k)) k (Pi.single a 1))
        (update (fun k => null i (f k)) k (Pi.single a 1)) (insert k S) σ = A ∧
      lace (fun k => null i (f k)) (fun k => null i (f k)) (insert k S) σ = B := by
  set w : ι → Fin N → ℂ := fun k => null i (f k) with hw
  have hτ := mover_unswap hσ
  have hs : σ = Equiv.swap k (σ k) * (Equiv.swap k (σ k) * σ) := by
    rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hr (S : Finset ι) (τ : Equiv.Perm ι) : 0 ≤ ∏ v ∈ S, skew i (f v) (f (τ v)) :=
    Finset.prod_nonneg fun v _ => (skew_bounds (hf _) (hf _)).1
  rcases Finset.mem_insert.mp (mover_mem hσ (Finset.mem_insert_self k S)) with h4 | h4
  · have h5 : σ ∈ movers S := by
      rwa [h4, Equiv.swap_self, show Equiv.refl ι * σ = σ from one_mul σ] at hτ
    have h6 (c : Fin N → ℂ) : lace (update w k c) (update w k c) (insert k S) σ =
        (c ⬝ᵥ c) * ((∏ v ∈ S, skew i (f v) (f (σ v)) : ℝ) : ℂ) := by
      have h7 := lace_close (update w k c) c hk h5
      rw [update_idem, update_self] at h7
      rw [h7, ← lace_null]
      refine congrArg _ (Finset.prod_congr rfl fun v hv => ?_)
      have h8 : v ≠ k := fun h => hk (h ▸ hv)
      have h9 : σ v ≠ k := fun h => hk (h ▸ mover_mem h5 hv)
      rw [update_of_ne h8, update_of_ne h9]
    refine ⟨N * ∏ v ∈ S, skew i (f v) (f (σ v)), ∏ v ∈ S, skew i (f v) (f (σ v)), le_rfl, ?_, ?_⟩
    · simp only [h6, single_dotProduct, Pi.single_eq_same, one_mul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rfl
    · have h7 := h6 (w k)
      rw [update_eq_self] at h7
      rw [h7, hw]
      simp only [null_dot, h0, skew]
      simp
  · obtain ⟨p, hp, _, h5⟩ := lace_through w (w k) hk h4 hτ
    rw [← hs, update_eq_self] at h5
    have h6 (a : Fin N) := lace_through w (Pi.single a 1) hk h4 hτ
    rw [← hs] at h6
    set R := ∏ v ∈ S.erase p, skew i (f v) (f ((Equiv.swap k (σ k) * σ) v)) with hR
    have hRe : ∏ v ∈ S.erase p, w v ⬝ᵥ w ((Equiv.swap k (σ k) * σ) v) = (R : ℂ) := by
      simp only [hw, null_dot, hR, Complex.ofReal_prod]
    refine ⟨skew i (f p) (f (σ k)) * R, R, ?_, ?_, ?_⟩
    · exact mul_le_mul_of_nonneg_right (((skew_bounds (hf _) (hf _)).2).trans hN') (hr _ _)
    · have h7 (a : Fin N) : lace (update w k (Pi.single a 1)) (update w k (Pi.single a 1))
          (insert k S) σ = w p a * w (σ k) a * R := by
        obtain ⟨p', hp', h8, h9⟩ := h6 a
        have h10 : p' = p := by
          rename_i h11
          exact (Equiv.swap k (σ k) * σ).injective (h8.trans h11.symm)
        rw [h9, h10, hRe]
        simp only [single_dotProduct, dotProduct_single, one_mul, mul_one]
        ring
      simp only [h7]
      rw [← Finset.sum_mul, show ∑ a, w p a * w (σ k) a = w p ⬝ᵥ w (σ k) from rfl]
      simp only [hw, null_dot, Complex.ofReal_mul]
    · rw [h5, hRe]
      simp only [hw, null_dot, h0, skew]
      simp

/-- One auxiliary double label is dropped. -/
theorem pairs_drop (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) {f : ι → Fin N → ℝ}
    (hf : ∀ k, ∑ a ∈ Finset.univ.erase i, f k a ^ 2 ≤ 1) (x : ι → I) (hk : k ∉ S) (h0 : f k = 0) :
    (mom u v J (pairs (fun k => null i (f k)) x S) 1).re ≤
      N * (mom u v J (pairs (fun k => null i (f k)) x (insert k S)) 1).re := by
  have hN : 2 ≤ N.val := by
    have h1 := Fin.val_ne_of_ne h
    omega
  choose! A B hAB hA hB using fun σ (hσ : σ ∈ movers (insert k S)) =>
    lace_colour (i := i) hN hf hk h0 hσ
  rw [mom_split _ x hk]
  simp only [mom_movers h hJ]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  let t (σ : Equiv.Perm ι) := tour u v hJ i j x none (insert k S) σ 1 /
    (vacancy (graph u v J hJ) i j 1).toReal
  have e1 : ∑ σ ∈ movers (insert k S), (∑ a : Fin N, lace (update (fun k => null i (f k)) k
      (Pi.single a 1)) (update (fun k => null i (f k)) k (Pi.single a 1)) (insert k S) σ) *
        (t σ : ℂ) = ((∑ σ ∈ movers (insert k S), A σ * t σ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun σ hσ => by rw [hA σ hσ, ← Complex.ofReal_mul]
  have e2 : ∑ σ ∈ movers (insert k S), lace (fun k => null i (f k)) (fun k => null i (f k))
      (insert k S) σ * (t σ : ℂ) = ((∑ σ ∈ movers (insert k S), B σ * t σ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun σ hσ => by rw [hB σ hσ, ← Complex.ofReal_mul]
  rw [e1, e2, Complex.ofReal_re, Complex.ofReal_re, Finset.mul_sum]
  refine Finset.sum_le_sum fun σ hσ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hAB σ hσ) (tour_ratio_nonneg h hJ x hσ)

/-- All auxiliary double labels are dropped. -/
theorem pairs_remove (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) {f : ι → Fin N → ℝ}
    (hf : ∀ k, ∑ a ∈ Finset.univ.erase i, f k a ^ 2 ≤ 1) (x : ι → I) (S O : Finset ι)
    (hd : Disjoint S O) (h0 : ∀ k ∈ O, f k = 0) :
    (mom u v J (pairs (fun k => null i (f k)) x S) 1).re ≤
      N ^ O.card * (mom u v J (pairs (fun k => null i (f k)) x (S ∪ O)) 1).re := by
  induction O using Finset.induction_on with
  | empty => simp
  | insert k O hk ih =>
    obtain ⟨h1, h2⟩ := Finset.disjoint_insert_right.mp hd
    have h3 := pairs_drop (u := u) (v := v) h hJ hf x (k := k) (S := S ∪ O)
      (by simp [h1, hk]) (h0 k (Finset.mem_insert_self k O))
    rw [Finset.union_insert, Finset.card_insert_of_notMem hk, pow_succ, mul_assoc]
    exact (ih h2 fun l hl => h0 l (Finset.mem_insert_of_mem hl)).trans
      (mul_le_mul_of_nonneg_left h3 (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
