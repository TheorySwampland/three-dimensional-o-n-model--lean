module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Weight

/-! The average of the two-point function of the residues over a small shell around a point is
at most its value for the ordinary labels, endpoint.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {q₀ b : Space} {κ δ ε : ℝ} {L m : ℕ}

/-- The four inequalities of the two steps. -/
theorem four_steps (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q₀ b : Space) (κ δ ε : ℝ) (L m : ℕ), 1 ≤ m → Staged q₀ b κ δ ε L (m + 2) →
      ∀ l η : ℝ, 0 < η → ∀ᶠ R in atTop, ∃ S X Y Z : ℝ, 0 ≤ S ∧ S ≤ 1 ∧
        |swayed i j ν L ε (stair q₀ κ δ (m + 2)) R 0| ≤ C ∧ X ^ 2 ≤ Y + C * (δ + 2 / m + η) ∧
        S ^ 2 - 2 * S * X + Y ≤ η ∧
        swayed i j ν L ε (stair q₀ κ δ (m + 2)) R 0 ^ 2 ≤ Z + C * (δ + 2 / m + η) ∧
        (S + l) ^ 2 - 2 * (S + l) * (X + l * swayed i j ν L ε (stair q₀ κ δ (m + 2)) R 0) + Y +
          2 * l * Z ≤ η := by
  obtain ⟨c₀,hc₀,h0⟩ := swayed_bound h hij hf
  obtain ⟨K₁,hK₁,h1⟩ := triple_low h hij hf
  obtain ⟨K₂,hK₂,h2⟩ := triple_high h hij hf
  obtain ⟨C₁,hC₁,h3⟩ := settle h hij hf hK₁ hc₀
  obtain ⟨C₂,hC₂,h4⟩ := settle h hij hf hK₂ hc₀
  refine ⟨c₀ + C₁ + C₂,by positivity,fun q₀ b κ δ ε L m hm hS l η hη => ?_⟩
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hδ := hS.steps.pos
  let P := stair q₀ κ δ (m + 2)
  let w := evenly m
  let r := firstly w
  have w0 := evenly_nonneg m
  have w1 := evenly_sum hm
  have r0 : ∀ k, 0 ≤ r k := firstly_nonneg w0
  have r1 : ∑ k, r k ≤ 1 := firstly_mass w0 w1
  have r2 (k : Fin (m + 2)) : r k ≤ 2 * w k := firstly_le w0 w1 k
  have r3 (k : Fin (m + 2)) (hk : w k = 0) : r k = 0 := le_antisymm ((r2 k).trans (by rw [hk]; simp)) (r0 k)
  have wz (k : Fin (m + 2)) (hk : w k ≠ 0) : k ≠ 0 ∧ k ≠ Fin.last (m + 1) :=
    ⟨fun e => hk (e ▸ evenly_zero m),fun e => hk (e ▸ evenly_last m)⟩
  have rz (k : Fin (m + 2)) (hk : r k ≠ 0) : k ≠ 0 ∧ k ≠ Fin.last (m + 1) := wz k fun e => hk (r3 k e)
  have lt_last {k : Fin (m + 2)} (hk : k ≠ Fin.last (m + 1)) : k < Fin.last (m + 1) :=
    lt_of_le_of_ne (Fin.le_last k) hk
  have pos0 {k : Fin (m + 2)} (hk : k ≠ 0) : 0 < k := Fin.pos_iff_ne_zero.mpr hk
  have val0 {k : Fin (m + 2)} (hk : k ≠ 0) : (k : ℕ) ≠ 0 := fun e => hk (Fin.ext e)
  have hb := h0 q₀ b κ δ ε L (m + 2) hS
  have s1 := h3 q₀ b κ δ ε L (m + 2) hS (Fin.last (m + 1)) r (2 / m) r0 r1
    (fun k => (r2 k).trans ((mul_le_mul_of_nonneg_left (evenly_le m k) two_pos.le).trans_eq (by ring)))
    (by positivity) (fun k hk => ⟨(rz k hk).2.symm,val0 (rz k hk).1⟩) (fun R k l => swept i j ν L ε P R k l)
    (hb.mono fun R hR k l _ _ hkl => hR.2 k l hkl) (fun k l hk hl hkl η hη =>
      h1 q₀ b κ δ ε L (m + 2) hS _ k l (lt_last (rz k hk).2) (lt_last (rz l hl).2) hkl η hη) η hη
  have s2 := h4 q₀ b κ δ ε L (m + 2) hS 0 w (2 / m) w0 w1.le
    (fun k => (evenly_le m k).trans (by gcongr; norm_num)) (by positivity)
    (fun k hk => ⟨(wz k hk).1.symm,val0 (wz k hk).1⟩) (fun R k l => swept i j ν L ε P R (min k l) 0)
    (hb.mono fun R hR k l hk hl hkl => hR.2 _ _ (by
      rcases min_choice k l with e | e <;> rw [e]
      · exact (wz k hk).1
      · exact (wz l hl).1)) (fun k l hk hl hkl η hη =>
      h2 q₀ b κ δ ε L (m + 2) hS _ k l (pos0 (wz k hk).1) (pos0 (wz l hl).1) hkl η hη) η hη
  have s3 := star_expect h hij hf hS r hη
  have s4 := star_expect h hij hf hS (fun k => r k + if k = 0 then l else 0) hη
  filter_upwards [hb,s1,s2,s3,s4] with R g0 g1 g2 g3 g4
  let V := swayed i j ν L ε P R
  let W := swept i j ν L ε P R
  have hW : ∀ k l, W k l = W l k := swept_comm P R
  have r00 : r 0 = 0 := r3 0 (evenly_zero m)
  have ord (u : Fin (m + 2) → ℝ) : ∑ k, ∑ l, (if k < l then 2 * (u k * u l) * W k l else 0) =
      ∑ k, ∑ l, if k ≠ l then u k * u l * W k l else 0 := by
    rw [← sum_ordered (a := fun k l => u k * u l * W k l) fun k l => by rw [hW,mul_comm (u k)]]
    simp only [mul_assoc]
  have e1 : ∑ k, (r k + if k = 0 then l else 0) = ∑ k, r k + l := by
    rw [Finset.sum_add_distrib]
    simp
  have e2 : ∑ k, (r k + if k = 0 then l else 0) * V k = ∑ k, r k * V k + l * V 0 := by
    simp only [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  refine ⟨∑ k, r k,∑ k, r k * V k,∑ k, ∑ l, if k ≠ l then r k * r l * W k l else 0,∑ k, r k * W k 0,
    Finset.sum_nonneg fun k _ => r0 k,r1,(g0.1 0).trans (by linarith),?_,?_,?_,?_⟩
  · have k1 : (∑ k, r k * V k) ^ 2 ≤ (∑ k, r k * |V (min (Fin.last (m + 1)) k)|) ^ 2 := by
      refine sq_le_sq' ?_ ?_
      · refine neg_le_of_neg_le ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [min_eq_right (Fin.le_last k),← mul_neg]
        exact mul_le_mul_of_nonneg_left (neg_le_abs _) (r0 k)
      · refine Finset.sum_le_sum fun k _ => ?_
        rw [min_eq_right (Fin.le_last k)]
        exact mul_le_mul_of_nonneg_left (le_abs_self _) (r0 k)
    have k2 : C₁ * (δ + 2 / m + η) ≤ (c₀ + C₁ + C₂) * (δ + 2 / m + η) := by
      gcongr
      linarith
    linarith
  · rw [ord] at g3
    exact g3
  · have k1 : ∑ k, w k * |V (min 0 k)| = |V 0| := by
      have : ∀ k : Fin (m + 2), min 0 k = 0 := fun k => min_eq_left (Fin.zero_le k)
      simp only [this,← Finset.sum_mul]
      rw [show ∑ k, w k = 1 from w1,one_mul]
    have k2 : ∑ k, r k * W k 0 = ∑ k, ∑ l, if k ≠ l then w k * w l * W (min k l) 0 else 0 :=
      firstly_sum w fun k => W k 0
    have k3 : C₂ * (δ + 2 / m + η) ≤ (c₀ + C₁ + C₂) * (δ + 2 / m + η) := by
      gcongr
      linarith
    change (∑ k, w k * |V (min 0 k)|) ^ 2 ≤ _ at g2
    rw [k1,sq_abs] at g2
    rw [k2]
    change V 0 ^ 2 ≤ _
    change V 0 ^ 2 ≤ (∑ k, ∑ l, if k ≠ l then w k * w l * W (min k l) 0 else 0) + _ at g2
    linarith
  · rw [ord,sum_extra hW r00] at g4
    change (∑ k, (r k + if k = 0 then l else 0)) ^ 2 - 2 * (∑ k, (r k + if k = 0 then l else 0)) *
      ∑ k, (r k + if k = 0 then l else 0) * V k + _ ≤ η at g4
    rw [e1,e2] at g4
    change (∑ k, r k + l) ^ 2 - 2 * (∑ k, r k + l) * (∑ k, r k * V k + l * V 0) + _ + _ ≤ η
    linarith

theorem exists_staged {q₀ : Space} {κ δ : ℝ} (hκ : 0 < κ) (hq : 3 * κ ≤ ‖q₀‖) (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 8) (n : ℕ) {ε₁ : ℝ} (hε₁ : 0 < ε₁) (D : ℝ) : ∃ (b : Space) (ε : ℝ) (L : ℕ),
      ε ≤ ε₁ ∧ D < L ∧ Staged q₀ b κ δ ε L n := by
  let M := 2 * ‖q₀‖ / δ + 1
  have hM : 0 < M := by positivity
  let b : Space := WithLp.toLp 2 fun _ => M
  have hb : M ≤ ‖b‖ := by
    have h1 := Tensor.abs_apply_le b 0
    exact (le_abs_self _).trans h1
  have hs : Steps q₀ b κ δ := by
    refine ⟨hκ,hδ,hδ',hq,?_,fun a => hM.ne'⟩
    calc 2 * ‖q₀‖ = δ * (2 * ‖q₀‖ / δ) := by field_simp
      _ ≤ δ * ‖b‖ := by gcongr; linarith
  have hr := hs.rung_pos n
  let ε := min ε₁ (rung κ δ n / 8)
  obtain ⟨L,hL⟩ := exists_nat_gt (max D (4 * ‖b‖ + 3 * ε))
  exact ⟨b,ε,L,min_le_left _ _,(le_max_left _ _).trans_lt hL,hs,by positivity,
    by linarith [min_le_right ε₁ (rung κ δ n / 8)],(le_max_right _ _).trans_lt hL⟩

/-- The average over a shell around `q₀`. -/
theorem top_average (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    {q₀ : Space} {κ : ℝ} (hκ : 0 < κ) (hq : 3 * κ ≤ ‖q₀‖) {η ε₁ : ℝ} (hη : 0 < η) (hε₁ : 0 < ε₁)
    (D : ℝ) : ∃ (ε : ℝ) (L : ℕ), 0 < ε ∧ ε ≤ ε₁ ∧ D < L ∧
      ∀ᶠ R in atTop, ∫ y, sway i j ν L ε R 0 y ∂dust q₀ κ ≤ 1 + η := by
  obtain ⟨C,hC,h1⟩ := four_steps h hij hf
  let l := min 1 (η / (4 * C))
  have hl : 0 < l := by positivity
  have hl1 : l ≤ 1 := min_le_left _ _
  have hlC : C * l ≤ η / 4 := by
    calc C * l ≤ C * (η / (4 * C)) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  let τ := min 1 (η * l / 8)
  have hτ : 0 < τ := by positivity
  let σ := τ ^ 2 / 2
  have hσ : 0 < σ := by positivity
  let e := min (1 / 8) (σ / (3 * (C + 1)))
  have he : 0 < e := by positivity
  have heC : (C + 1) * (3 * e) ≤ σ := by
    calc _ ≤ (C + 1) * (3 * (σ / (3 * (C + 1)))) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  obtain ⟨m,hm⟩ := exists_nat_ge (max 1 (2 / e))
  have hm1 : 1 ≤ m := by exact_mod_cast (le_max_left _ _).trans hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm1
  have hme : 2 / (m:ℝ) ≤ e := by
    have h2 := (le_max_right _ _).trans hm
    rw [div_le_iff₀ he] at h2
    rw [div_le_iff₀ hm']
    linarith
  obtain ⟨b,ε,L,hε,hD,hS⟩ := exists_staged hκ hq he (min_le_left _ _) (m + 2) hε₁ D
  refine ⟨ε,L,hS.pos,hε,hD,?_⟩
  filter_upwards [h1 q₀ b κ e ε L m hm1 hS l e he] with R ⟨S,X,Y,Z,g1,g2,g3,g4,g5,g6,g7⟩
  have h2 : C * (e + 2 / m + e) ≤ σ := by
    calc _ ≤ (C + 1) * (3 * e) := by
          refine mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ ≤ σ := heC
  have h3 : e ≤ σ := by nlinarith [mul_pos hC he]
  have h4 := value_le (σ := σ) g1 g2 hl hl1 g3 (g4.trans (by linarith)) (g5.trans h3)
    (g6.trans (by linarith)) (g7.trans h3)
  have h5 : √(2 * σ) = τ := by
    rw [show 2 * σ = τ ^ 2 by simp only [σ]; ring,Real.sqrt_sq hτ.le]
  have h6 : (σ + 3 * √(2 * σ)) / l + σ ≤ η / 2 := by
    rw [h5]
    have h7 : σ ≤ τ / 2 := by
      have : τ ≤ 1 := min_le_left _ _
      simp only [σ]
      nlinarith
    have h8 : σ ≤ τ / 2 / l := h7.trans (by
      rw [le_div_iff₀ hl]
      nlinarith)
    have h9 : 4 * τ / l ≤ η / 2 := by
      rw [div_le_iff₀ hl]
      linarith [min_le_right 1 (η * l / 8)]
    calc _ ≤ (τ / 2 + 3 * τ) / l + τ / 2 / l := by gcongr
      _ = 4 * τ / l := by ring
      _ ≤ _ := h9
  have h7 : swayed i j ν L ε (stair q₀ κ e (m + 2)) R 0 = ∫ y, sway i j ν L ε R 0 y ∂dust q₀ κ := by
    have h8 := expect_one (q₀ := q₀) (κ := κ) (δ := e) (0 : Fin (m + 2))
      (f := fun y => sway i j ν L ε R 0 y)
      (measurable_sway (i := i) (j := j) (ν := ν) L ε R measurable_const measurable_id)
    have h9 : shellLaw q₀ κ e ((0 : Fin (m + 2)) : ℕ) = dust q₀ κ := by simp [shellLaw,rung]
    rw [h9] at h8
    exact h8
  rw [← h7]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
