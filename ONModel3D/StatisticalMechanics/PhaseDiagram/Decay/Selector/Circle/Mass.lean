module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Full

/-! The mean of diagonal double labels without trace is the sum over the permutations without
fixed points of the colour factors of their cycles times nonnegative masses. The masses of
the permutations with one cycle add up to the circle integral with all marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open MeasureTheory Set Function
open Graph.Bridge
open MvPolynomial (X C)

variable {I E ι : Type} [Fintype I] [Fintype E] [DecidableEq I] [Fintype ι] [LinearOrder ι]
  {N : ℕ+} {i j : Fin N} {u v : E → I} {J : E → ℝ} {σ : Equiv.Perm ι}

/-- The mass of a permutation of all marks with the vacuum divided out. Every cycle has a
factor two, so that it is measured like the circle integral. -/
def mass (u v : E → I) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (i j : Fin N) (x : ι → I)
    (σ : Equiv.Perm ι) : ℝ :=
  2 ^ σ.cycleFactorsFinset.card * tour u v hJ i j x none Finset.univ σ 1 /
    (vacancy (graph u v J hJ) i j 1).toReal

theorem mem_all (σ : Equiv.Perm ι) : σ ∈ movers (Finset.univ : Finset ι) :=
  mem_movers.mpr fun v hv => absurd (Finset.mem_univ v) hv

omit [DecidableEq I] in
theorem empty_pos (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) :
    0 < (vacancy (graph u v J hJ) i j 1).toReal := by
  have hp : ∀ x : I, (0 : ℝ) < (1 : I → ℝ) x := fun _ => one_pos
  exact ENNReal.toReal_pos (vacancy_ne_zero h hJ hp) (vacancy_ne_top h hJ hp)

theorem mass_nonneg (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (x : ι → I) (σ : Equiv.Perm ι) :
    0 ≤ mass u v hJ i j x σ := by
  have h1 := ((closed_opened (u := u) (v := v) h hJ x Finset.univ).1 1 (fun _ => one_pos)
    le_rfl).1 σ (mem_all σ)
  exact div_nonneg (mul_nonneg (by positivity) h1.1) ENNReal.toReal_nonneg

/-- The mean of double labels of rank one. -/
theorem mom_pairs (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (x : ι → I) (w : ι → Fin N → ℂ) :
    mom u v J (pairs w x Finset.univ) 1 = ∑ σ : Equiv.Perm ι,
      (1 / 2) ^ σ.cycleFactorsFinset.card * (∏ v, w v ⬝ᵥ w (σ v)) * mass u v hJ i j x σ := by
  have hz : ((vacancy (graph u v J hJ) i j 1).toReal : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (empty_pos h hJ).ne'
  have h1 := ((closed_opened (u := u) (v := v) h hJ x Finset.univ).1 1 (fun _ => one_pos)
    le_rfl).2 w
  have h2 : movers (Finset.univ : Finset ι) = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr mem_all
  rw [h2, full] at h1
  refine mul_left_cancel₀ hz (h1.trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h3 : (1 / 2 : ℂ) ^ σ.cycleFactorsFinset.card * 2 ^ σ.cycleFactorsFinset.card = 1 := by
    rw [← mul_pow]
    norm_num
  rw [mass, lace]
  push_cast
  field_simp
  linear_combination (-(∏ v, w v ⬝ᵥ w (σ v)) * tour u v hJ i j x none Finset.univ σ 1) * h3

omit [Fintype I] [DecidableEq I] [LinearOrder ι] in
theorem marks_pairs [DecidableEq ι] (χ : ι → Fin N → ℂ) (x : ι → I) :
    (marks χ x Finset.univ : Field I N) = ∑ a : ι → Fin N, C (∏ v, χ v (a v)) *
      pairs (fun v => Pi.single (a v) 1) x Finset.univ := by
  have h1 (b : Fin N) (y : I) : leg (Pi.single b 1) y = (X (y, b) : Field I N) := by
    rw [leg, Finset.sum_eq_single_of_mem b (Finset.mem_univ b) fun c _ hc => by
      rw [Pi.single_eq_of_ne hc, map_zero, zero_mul], Pi.single_eq_same, map_one, one_mul]
  simp only [marks, mark, Finset.prod_univ_sum, Fintype.piFinset_univ, pairs, h1, map_prod,
    ← Finset.prod_mul_distrib]

/-- The mean of diagonal double labels without trace. -/
theorem mom_marks (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (x : ι → I) (χ : ι → Fin N → ℂ)
    (h0 : ∀ v, ∑ a, χ v a = 0) :
    mom u v J (marks χ x Finset.univ) 1 = ∑ σ : Equiv.Perm ι with ∀ v, σ v ≠ v,
      (∏ c ∈ σ.cycleFactorsFinset, 1 / 2 * ∑ a, ∏ v ∈ c.support, χ v a) * mass u v hJ i j x σ := by
  have hd (a : ι → Fin N) (σ : Equiv.Perm ι) : (∏ v, (Pi.single (a v) 1 : Fin N → ℂ) ⬝ᵥ
      Pi.single (a (σ v)) 1) = if ∀ v, a (σ v) = a v then 1 else 0 := by
    have h1 (v : ι) : (Pi.single (a v) 1 : Fin N → ℂ) ⬝ᵥ Pi.single (a (σ v)) 1 =
        if a (σ v) = a v then 1 else 0 := by
      rw [single_one_dotProduct, Pi.single_apply]
      exact if_congr eq_comm rfl rfl
    simp only [h1, Finset.prod_ite_zero, Finset.mem_univ, forall_true_left, Finset.prod_const_one]
  have hs : mom u v J (marks χ x Finset.univ) 1 =
      ∑ a : ι → Fin N, (∏ v, χ v (a v)) * mom u v J (pairs (fun v => Pi.single (a v) 1) x
        Finset.univ) 1 := by
    have hz : ((vacancy (graph u v J hJ) i j 1).toReal : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (empty_pos h hJ).ne'
    have h2 (F : Field I N) : full u v hJ i j F 1 =
      ((vacancy (graph u v J hJ) i j 1).toReal : ℂ) * mom u v J F 1 := rfl
    refine mul_left_cancel₀ hz ?_
    rw [← h2, marks_pairs, full_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [full_smul, h2]; ring
  rw [hs]
  simp only [mom_pairs h hJ, hd, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have ht : ∑ a : ι → Fin N, (∏ v, χ v (a v)) * ((1 / 2) ^ σ.cycleFactorsFinset.card *
      (if ∀ v, a (σ v) = a v then 1 else 0) * (mass u v hJ i j x σ : ℂ)) =
        tone χ σ * ((1 / 2) ^ σ.cycleFactorsFinset.card * mass u v hJ i j x σ) := by
    rw [tone, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  rw [ht]
  split_ifs with hσ
  · simp only [← Finset.mul_sum]
    rw [tone_cycles χ hσ, Finset.prod_mul_distrib, Finset.prod_const]
    ring
  · push Not at hσ
    obtain ⟨k, hk⟩ := hσ
    rw [tone_fixed χ hk (h0 k), zero_mul]

theorem wheel_card [Nontrivial ι] (hσ : σ ∈ wheels (Finset.univ : Finset ι)) :
    σ.cycleFactorsFinset.card = 1 ∧ ∀ v, σ v ≠ v := by
  have h1 : σ.IsCycleOn ((Finset.univ : Finset ι) : Set ι) := (mem_wheels.mp hσ).2
  rw [Finset.coe_univ] at h1
  have h3 (v : ι) : σ v ≠ v := h1.apply_ne Set.nontrivial_univ (Set.mem_univ v)
  have h4 : σ.IsCycle := by
    obtain ⟨v⟩ : Nonempty ι := inferInstance
    exact ⟨v, h3 v, fun w _ => h1.2 (Set.mem_univ v) (Set.mem_univ w)⟩
  exact ⟨by rw [h4.cycleFactorsFinset_eq_singleton, Finset.card_singleton], h3⟩

/-- The permutations with one cycle carry the circle integral with all marks. -/
theorem mass_wheels [Nontrivial ι] (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (x : ι → I) (m : ι)
    (hm : ∀ k, m ≤ k) : ((∑ σ ∈ wheels Finset.univ, mass u v hJ i j x σ : ℝ) : ℂ) =
      ∫ T, ∏ k ∈ Finset.univ.erase m, (T (x k) : ℂ) ∂path u v hJ i j (x m) (x m) := by
  have hz : ((vacancy (graph u v J hJ) i j 1).toReal : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (empty_pos h hJ).ne'
  have hS : (Finset.univ : Finset ι).Nonempty := ⟨m, Finset.mem_univ m⟩
  have h1 : (Finset.univ : Finset ι).min' hS = m :=
    le_antisymm (Finset.min'_le _ _ (Finset.mem_univ m)) (hm _)
  have h2 := wheel_chain (u := u) (v := v) h hJ x (Finset.univ.erase m) m
    (Finset.notMem_erase m _) (x m) 1 (fun _ => one_pos) le_rfl
  rw [Finset.insert_erase (Finset.mem_univ m), worn_path h hJ] at h2
  simp only [mom_unit, mul_one] at h2
  refine mul_left_cancel₀ hz ?_
  have h4 : ∑ σ ∈ wheels Finset.univ, mass u v hJ i j x σ =
      2 * (∑ σ ∈ wheels Finset.univ, tour u v hJ i j x (some (x m, m)) (Finset.univ.erase m) σ 1) /
        (vacancy (graph u v J hJ) i j 1).toReal := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [mass, (wheel_card hσ).1, pow_one, tour_start hJ x hS, h1]
  rw [h4]
  push_cast at h2 ⊢
  rw [h2]
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
