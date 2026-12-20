module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReverseFejer

/-! The translated small-box estimate in os/envelope.md. Compare
the mixed inner product of two translated sums to their common
diagonal, then keep only displacements with a large overlap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory StatisticalMechanics.PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {p : ℕ}

theorem shifted_spin_sum_le (ht : IsTranslationInvariant ν) (S : Finset Site) (t : Site) :
    ∑ x ∈ S, ∑ y ∈ S, spinTwoPoint ν (t+(y-x)) ≤ spinForm ν S (fun _ => 1) := by
  let V (u : Site) (σ : SpinConfiguration N) := ∑ x ∈ S, (σ (u+x)).val
  have hc (u) : Continuous (V u) := continuous_finsetSum _ fun _ _ => continuous_spin _ _
  have hi (u v) : Integrable (fun σ => ⟪V u σ,V v σ⟫_ℝ) ν.toMeasure :=
    ((hc u).inner (hc v)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (u v) : (∫ σ, ⟪V u σ,V v σ⟫_ℝ ∂ν.toMeasure) =
      ∑ x ∈ S, ∑ y ∈ S, spinTwoPoint ν ((v-u)+(y-x)) := by
    have hi' (x y : Site) : Integrable
        (fun σ : SpinConfiguration N => ⟪(σ (u+x)).val,(σ (v+y)).val⟫_ℝ) ν.toMeasure :=
      ((continuous_spin N _).inner (continuous_spin N _)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    simp only [V,sum_inner]
    simp only [inner_sum]
    rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hi' x y)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ (fun y _ => hi' x y)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_spin_inner_eq ht,show v + y - (u+x) = v-u+(y-x) by abel]
  have h : 0 ≤ ∫ σ, ⟪V 0 σ,V 0 σ⟫_ℝ - 2 * ⟪V 0 σ,V t σ⟫_ℝ +
      ⟪V t σ,V t σ⟫_ℝ ∂ν.toMeasure := by
    apply integral_nonneg
    intro σ
    dsimp only [Pi.zero_apply]
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,← norm_sub_sq_real]
    exact sq_nonneg _
  have hsub : Integrable (fun σ => ⟪V 0 σ,V 0 σ⟫_ℝ - 2 * ⟪V 0 σ,V t σ⟫_ℝ)
      ν.toMeasure := (hi 0 0).sub ((hi 0 t).const_mul 2)
  rw [integral_add hsub (hi t t),
    integral_sub (hi 0 0) ((hi 0 t).const_mul 2),integral_const_mul,he,he,he] at h
  simp only [sub_zero,sub_self,zero_add] at h
  simp only [spinForm,one_mul]
  linarith only [h]

theorem shifted_overlap_le (hg : ∀ x, 0 ≤ spinTwoPoint ν x)
    (S D : Finset Site) (t : Site) :
    ∑ w ∈ D, ((overlapping S w).card : ℝ) * spinTwoPoint ν (t+w) ≤
      ∑ x ∈ S, ∑ y ∈ S, spinTwoPoint ν (t+(y-x)) := by
  have he (w : Site) : ((overlapping S w).card : ℝ) * spinTwoPoint ν (t+w) =
      ∑ x ∈ S, if w+x ∈ S then spinTwoPoint ν (t+w) else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,overlapping]
  simp only [he]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  let A := D.filter fun w => w+x ∈ S
  have hsub : A.image (fun w => w+x) ⊆ S := by
    intro y hy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp hw).2
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hg (t+(y-x)))
  rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h),← Finset.sum_filter]
  simp only [add_sub_cancel_right,A]
  exact le_rfl

theorem overlap_lower {w : Site} (hw : w ∈ box p) :
    (p+1)^3 ≤ (overlapping (sampleBox (2*p+1)) w).card := by
  rw [overlapping_card]
  have he : (p+1)^3 = ∏ _ : Fin 3, (p+1) := by simp
  rw [he]
  refine Finset.prod_le_prod fun i _ => ?_
  have h := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hw i)
  omega

theorem box_dist_le {w : Site} (hw : w ∈ box p) : dist w 0 ≤ (p:ℝ) := by
  refine (dist_pi_le_iff (by positivity : 0 ≤ (p:ℝ))).mpr fun i => ?_
  rw [Int.dist_eq,Pi.zero_apply,Int.cast_zero,sub_zero,abs_le]
  exact_mod_cast Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hw i)

theorem succ_cube_le_card_box (p : ℕ) : (p+1)^3 ≤ (box p).card := by
  rw [← sampleBox_card]
  apply Finset.card_le_card
  intro x hx
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
  have h := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hx i)
  omega

theorem shifted_box_le (ht : IsTranslationInvariant ν) (hg : ∀ x, 0 ≤ spinTwoPoint ν x)
    (p : ℕ) (t : Site) :
    ∑ w ∈ box p, spinTwoPoint ν (t+w) ≤ 8 * susceptibility ν (2*p) := by
  let S := sampleBox (2*p+1)
  have hrow (x : Site) (hx : x ∈ S) :
      ∑ y ∈ S, spinTwoPoint ν (y-x) ≤ susceptibility ν (2*p) := by
    apply sum_spinTwoPoint_le hg
    intro y hy
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
    have h := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hx i)
    have k := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hy i)
    rw [Pi.sub_apply]
    omega
  have hform : spinForm ν S (fun _ => 1) ≤ ((2:ℝ)*p+1)^3 * susceptibility ν (2*p) := by
    have h := Finset.sum_le_card_nsmul _ _ _ hrow
    simpa only [S,spinForm,one_mul,nsmul_eq_mul,sampleBox_card,Nat.cast_pow,Nat.cast_add,
      Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((p:ℝ)+1)^3)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun w hw => mul_le_mul_of_nonneg_right
    (show ((p:ℝ)+1)^3 ≤ ((overlapping S w).card:ℝ) by exact_mod_cast overlap_lower hw)
    (hg (t+w)))).trans ?_
  refine (shifted_overlap_le hg S (box p) t).trans ((shifted_spin_sum_le ht S t).trans
    (hform.trans ?_))
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (susceptibility_pos hg _).le
  refine (pow_le_pow_left₀ (by positivity) (by linarith : 2*(p:ℝ)+1 ≤ 2*(p+1)) 3).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
