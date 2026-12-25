module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Generic

/-! The three moments of the marks and the inequality of star.md for points in general position,
with the residues at a fixed scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {a b m p q x y z : Space} {ε : ℝ} {L n : ℕ}

theorem posed_bare (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ p q : Space, p ≠ q → ∀ᶠ R in atTop,
      0 ≤ bare i j ν R p q ∧ bare i j ν R p q ≤ C * (‖p - q‖⁻¹) ^ 2 := by
  obtain ⟨C,hC,h1⟩ := bare_bound h hij hf (hf.regular h hij) (hf.null h hij) (hf.expansion h hij)
    (hf.positive h hij)
  refine ⟨C,hC,fun p q hpq => (h1 p q hpq).mono fun R hR => ⟨bare_nonneg h hij R p q,hR.trans_eq ?_⟩⟩
  rw [inv_pow,div_eq_mul_inv]

private theorem link_scale (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hF : Posed L ε [p,q]) {e : ℝ} (he : 0 < e) (he' : e ≤ ε) :
    Tendsto (fun R => link i j ν L e R p q - link i j ν L ε R p q) atTop (𝓝 0) := by
  simp only [Posed,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    List.pairwise_cons,IsEmpty.forall_iff,implies_true,List.Pairwise.nil,and_true] at hF
  exact link_change (hf.null h hij) he he' hF.2.2 (by linarith [hF.1.1,norm_nonneg p])
    (by linarith [hF.1.2,norm_nonneg q])

private theorem fork_scale (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hF : Posed L ε [m,p,q]) {e : ℝ} (he : 0 < e) (he' : e ≤ ε) :
    Tendsto (fun R => fork i j ν L e R m p q - fork i j ν L ε R m p q) atTop (𝓝 0) := by
  simp only [Posed,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    List.pairwise_cons,IsEmpty.forall_iff,implies_true,List.Pairwise.nil,and_true] at hF
  obtain ⟨⟨l1,l2,l3⟩,⟨⟨-,h3⟩,-,h4⟩,-,h5⟩ := hF
  exact fork_change (hf.null h hij) he he' h3 h4 h5 (by linarith [norm_nonneg m])
    (by linarith [norm_nonneg p]) (by linarith [norm_nonneg q])

theorem posed_mass (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hε : 0 < ε) (hF : Posed L ε [a,b,x]) : Tendsto (fun R => mass i j ν R a b x -
      coefficient i j ν R * (‖a - x‖⁻¹ * ‖b - x‖⁻¹)) atTop (𝓝 0) := by
  obtain ⟨r,hr,hrε,h2⟩ := hF.room hε
  simp only [Posed,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    List.pairwise_cons,IsEmpty.forall_iff,implies_true,List.Pairwise.nil,and_true] at hF h2
  obtain ⟨⟨l1,l2,l3⟩,-⟩ := hF
  obtain ⟨⟨f1,f2⟩,f3⟩ := h2
  exact mass_limit h hij (hf.expansion h hij) (hf.constant h hij) (ε := r / 32) (by positivity)
    (by linarith) (by linarith [norm_nonneg a]) (by linarith [norm_nonneg b])
    (by linarith [norm_nonneg x]) f1 f2 f3

theorem posed_swing (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hε : 0 < ε) (hF : Posed L ε [a,b,x,y]) : Tendsto (fun R => swing i j ν R a b x y -
      (‖a - y‖⁻¹ * ‖b - x‖⁻¹ - ‖a - x‖⁻¹ * ‖b - y‖⁻¹) * link i j ν L ε R x y) atTop (𝓝 0) := by
  obtain ⟨r,hr,hrε,h2⟩ := hF.room hε
  have h3 := link_scale h hij hf (hF.sublist (d := [x,y]) (by simp)) (e := r / 64)
    (by positivity) (by linarith)
  simp only [Posed,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    List.pairwise_cons,IsEmpty.forall_iff,implies_true,List.Pairwise.nil,and_true] at hF h2
  obtain ⟨⟨l1,l2,l3,l4⟩,-⟩ := hF
  obtain ⟨⟨f1,f2,f3⟩,⟨f4,f5⟩,f6⟩ := h2
  have h4 := swing_limit h hij (hf.expansion h hij) (hf.constant h hij) (hf.exclude h hij)
    (hf.null h hij) (ε := r / 64) (by positivity) (by linarith) (by linarith [norm_nonneg a])
    (by linarith [norm_nonneg b]) (by linarith [norm_nonneg x]) (by linarith [norm_nonneg y])
    f1 f2 f3 f4 f5 f6
  have h5 := h4.add (h3.const_mul (‖a - y‖⁻¹ * ‖b - x‖⁻¹ - ‖a - x‖⁻¹ * ‖b - y‖⁻¹))
  rw [mul_zero,add_zero] at h5
  exact h5.congr fun R => by ring

theorem posed_cost (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hε : 0 < ε) (hF : Posed L ε [a,b,x,y,z]) : Tendsto (fun R => cost i j ν R a b x y z -
      (order i j ν L ε R a b x y z + order i j ν L ε R a b y x z + order i j ν L ε R a b z x y) / 8)
      atTop (𝓝 0) := by
  obtain ⟨r,hr,hrε,h2⟩ := hF.room hε
  have hs := hF.sublist (d := [x,y,z]) (by simp)
  have h3 := fork_scale h hij hf hs (e := r / 64) (by positivity) (by linarith)
  simp only [Posed,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    List.pairwise_cons,IsEmpty.forall_iff,implies_true,List.Pairwise.nil,and_true] at hF h2
  obtain ⟨⟨l1,l2,l3,l4,l5⟩,-,-,⟨⟨s1,d1⟩,s2,d2⟩,s3,d3⟩ := hF
  obtain ⟨⟨f1,f2,f3,f4⟩,⟨f5,f6,f7⟩,⟨f8,f9⟩,f10⟩ := h2
  have h4 := fork_scale (L := L) (ε := ε) (m := y) (p := x) (q := z) h hij hf ⟨by simp [l3,l4,l5],by
    simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
      IsEmpty.forall_iff,implies_true,List.Pairwise.nil,and_true]
    exact ⟨⟨⟨s1.symm,by rwa [norm_sub_rev]⟩,s3,d3⟩,s2,d2⟩⟩ (e := r / 64) (by positivity) (by linarith)
  have h5 := fork_scale (L := L) (ε := ε) (m := z) (p := x) (q := y) h hij hf ⟨by simp [l3,l4,l5],by
    simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
      IsEmpty.forall_iff,implies_true,List.Pairwise.nil,and_true]
    exact ⟨⟨⟨s2.symm,by rwa [norm_sub_rev]⟩,s3.symm,by rwa [norm_sub_rev]⟩,s1,d1⟩⟩ (e := r / 64)
      (by positivity) (by linarith)
  have h6 := cost_limit h hij (hf.expansion h hij) (hf.constant h hij) (hf.exclude h hij)
    (hf.null h hij) (ε := r / 64) (by positivity) (by linarith) (by linarith [norm_nonneg a])
    (by linarith [norm_nonneg b]) (by linarith [norm_nonneg x]) (by linarith [norm_nonneg y])
    (by linarith [norm_nonneg z]) f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  have h7 := h6.add (((h3.const_mul ((‖a - y‖⁻¹ * ‖b - z‖⁻¹ + ‖a - z‖⁻¹ * ‖b - y‖⁻¹) / 8)).add
    (h4.const_mul ((‖a - x‖⁻¹ * ‖b - z‖⁻¹ + ‖a - z‖⁻¹ * ‖b - x‖⁻¹) / 8))).add
      (h5.const_mul ((‖a - x‖⁻¹ * ‖b - y‖⁻¹ + ‖a - y‖⁻¹ * ‖b - x‖⁻¹) / 8)))
  simp only [mul_zero,add_zero] at h7
  refine h7.congr fun R => ?_
  simp only [order]
  ring

/-- The inequality of star.md without the two-point functions of the double labels. -/
theorem posed_star (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hε : 0 < ε) {q : Fin n → Space} (hF : Posed L ε (p :: List.ofFn q)) (u : Fin n → ℝ) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ R in atTop, (∑ k, u k) ^ 2 - 2 * (∑ k, u k) * ∑ k, u k * sway i j ν L ε R p (q k) +
      ∑ k, ∑ l, (if k < l then 2 * (u k * u l) * sweep i j ν L ε R p (q k) (q l) else 0) ≤ η := by
  obtain ⟨r,hr,hrε,h2⟩ := hF.room hε
  obtain ⟨f1,f2⟩ := List.pairwise_cons.mp h2
  obtain ⟨p1,p2⟩ := List.pairwise_cons.mp hF.2
  have hq (k : Fin n) : q k ∈ List.ofFn q := List.mem_ofFn.mpr ⟨k,rfl⟩
  have g1 (k : Fin n) := f1 _ (hq k)
  have s1 (k : Fin n) := p1 _ (hq k)
  have g2 := List.pairwise_ofFn.mp f2
  have s2 := List.pairwise_ofFn.mp p2
  have lp := hF.1 p List.mem_cons_self
  have lq (k : Fin n) := hF.1 _ (List.mem_cons_of_mem _ (hq k))
  have hne {x y : Space} (h : Far r x y) (a : Fin 3) : x a ≠ y a := fun e => by
    have := h a
    rw [e,sub_self,abs_zero] at this
    linarith
  have g3 (k l : Fin n) (hkl : k ≠ l) : Far r (q k) (q l) := by
    rcases lt_or_gt_of_ne hkl with h | h
    · exact g2 h
    · exact (g2 h).symm
  obtain ⟨A,B,hA,hp⟩ := hf.positive h hij
  let e := r / 64
  have he : 0 < e := by positivity
  have heε : e ≤ ε := by simp only [e]; linarith
  have hst := hf.star h hij n p q (fun k => u k * ‖p - q k‖) r e L he (by simp only [e]; linarith)
    ⟨fun k => (g1 k).apart hr,fun k l hkl => (g3 k l hkl).apart hr,⟨0,fun k => hne (g1 k) 0⟩,
      fun k => ⟨0,(hne (g1 k) 0).symm,fun l hl => hne (g3 k l hl.symm) 0⟩⟩
    (by linarith [norm_nonneg p]) (fun k => by linarith [lq k,norm_nonneg (q k)])
    (4 * A * (η / 2)) (by positivity)
  have hl : Tendsto (fun R => ∑ k, u k * ‖p - q k‖ * (link i j ν L e R p (q k) -
      link i j ν L ε R p (q k))) atTop (𝓝 0) := by
    have h3 := tendsto_finsetSum Finset.univ fun k _ => (link_scale (L := L) h hij hf (p := p) (q := q k)
      ⟨by simp [lp,lq k],by simpa using s1 k⟩ he heε).const_mul (u k * ‖p - q k‖)
    simpa using h3
  have hk : Tendsto (fun R => ∑ k, ∑ l, if k < l then u k * ‖p - q k‖ * (u l * ‖p - q l‖) *
      (fork i j ν L e R p (q k) (q l) - fork i j ν L ε R p (q k) (q l)) else 0) atTop (𝓝 0) := by
    have h3 := tendsto_finsetSum Finset.univ fun k _ => tendsto_finsetSum Finset.univ fun l _ =>
      (show Tendsto (fun R => if k < l then u k * ‖p - q k‖ * (u l * ‖p - q l‖) *
        (fork i j ν L e R p (q k) (q l) - fork i j ν L ε R p (q k) (q l)) else 0) atTop (𝓝 0) by
          by_cases hkl : k < l
          · simp only [hkl,ite_true]
            have h4 := (fork_scale (L := L) h hij hf (m := p) (p := q k) (q := q l) ⟨by simp [lp,lq k,lq l],by
              simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
                forall_eq,IsEmpty.forall_iff,implies_true,List.Pairwise.nil,and_true]
              exact ⟨⟨s1 k,s1 l⟩,s2 hkl⟩⟩ he heε).const_mul (u k * ‖p - q k‖ * (u l * ‖p - q l‖))
            rwa [mul_zero] at h4
          · simp only [hkl,ite_false]
            exact tendsto_const_nhds)
    simpa using h3
  let S := ∑ k, u k
  let κ := min (A ^ 2 * η / (4 * (|S| + 1))) (A ^ 3 * η / 2)
  have hκ : 0 < κ := by positivity
  filter_upwards [hst,hp,hl.abs.eventually_le_const (by rw [abs_zero]; exact hκ),
    hk.abs.eventually_le_const (by rw [abs_zero]; exact hκ)] with R h3 h4 h5 h6
  set α := coefficient i j ν R
  have hα : 0 < α := hA.trans_le h4.1
  have hd (k : Fin n) : ‖p - q k‖ ≠ 0 := by
    have := (s1 k).2
    linarith
  have e1 : ∑ k, u k * ‖p - q k‖ * ‖p - q k‖⁻¹ = S := Finset.sum_congr rfl fun k _ => by
    rw [mul_assoc,mul_inv_cancel₀ (hd k),mul_one]
  let Λ (e : ℝ) := ∑ k, u k * ‖p - q k‖ * link i j ν L e R p (q k)
  let Φ (e : ℝ) := ∑ k, ∑ l, if k < l then u k * ‖p - q k‖ * (u l * ‖p - q l‖) *
    fork i j ν L e R p (q k) (q l) else 0
  let B' := ∑ k, (u k * ‖p - q k‖) ^ 2 * bare i j ν R p (q k)
  have hB : 0 ≤ B' := Finset.sum_nonneg fun k _ =>
    mul_nonneg (sq_nonneg _) (bare_nonneg h hij R _ _)
  have h7 : 4 * α * S ^ 2 - 2 / α * S * Λ e + B' / α + Φ e / α ^ 2 ≤ 2 * A * η := by
    have h8 : star i j ν L e p q (fun k => u k * ‖p - q k‖) R =
        4 * α * S ^ 2 - 2 / α * S * Λ e + B' / α + Φ e / α ^ 2 := by
      simp only [star,e1]
      rfl
    rw [← h8]
    exact h3.trans_eq (by ring)
  have h8 : |Λ e - Λ ε| ≤ κ := by
    simp only [Λ,← Finset.sum_sub_distrib,← mul_sub]
    exact h5
  have h9 : |Φ e - Φ ε| ≤ κ := by
    refine le_of_eq_of_le (congrArg abs ?_) h6
    simp only [Φ,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · ring
    · ring
  have e2 : ∑ k, u k * sway i j ν L ε R p (q k) = Λ ε / (4 * α ^ 2) := by
    simp only [Λ,Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by rw [sway]; ring
  have e3 : ∑ k, ∑ l, (if k < l then 2 * (u k * u l) * sweep i j ν L ε R p (q k) (q l) else 0) =
      Φ ε / (4 * α ^ 3) := by
    simp only [Φ,Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · rw [sweep]
      ring
    · ring
  rw [e2,e3]
  have h10 : S * (Λ e - Λ ε) ≤ A ^ 2 * η / 4 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    calc |S| * |Λ e - Λ ε| ≤ (|S| + 1) * (A ^ 2 * η / (4 * (|S| + 1))) :=
          mul_le_mul (by linarith) (h8.trans (min_le_left _ _)) (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  have h11 : -(Φ e - Φ ε) ≤ A ^ 3 * η / 2 := (neg_le_abs _).trans (h9.trans (min_le_right _ _))
  have h12 : 4 * α * (S ^ 2 - 2 * S * (Λ ε / (4 * α ^ 2)) + Φ ε / (4 * α ^ 3)) =
      (4 * α * S ^ 2 - 2 / α * S * Λ e + B' / α + Φ e / α ^ 2) - B' / α +
        2 / α * (S * (Λ e - Λ ε)) + -(Φ e - Φ ε) / α ^ 2 := by
    field_simp
    ring
  have h13 : 2 / α * (S * (Λ e - Λ ε)) ≤ A * η / 2 := by
    calc _ ≤ 2 / α * (A ^ 2 * η / 4) := by gcongr
      _ ≤ 2 / A * (A ^ 2 * η / 4) := by gcongr; exact h4.1
      _ = _ := by field_simp; ring
  have h14 : -(Φ e - Φ ε) / α ^ 2 ≤ A * η / 2 := by
    calc _ ≤ A ^ 3 * η / 2 / α ^ 2 := by gcongr
      _ ≤ A ^ 3 * η / 2 / A ^ 2 := by gcongr; exact h4.1
      _ = _ := by field_simp
  have h15 : 0 ≤ B' / α := by positivity
  have h16 : A * η ≤ α * η := mul_le_mul_of_nonneg_right h4.1 hη.le
  have h17 : 0 ≤ α * η := by positivity
  refine le_of_mul_le_mul_left (?_ : 4 * α * _ ≤ 4 * α * η) (by positivity)
  rw [h12]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
