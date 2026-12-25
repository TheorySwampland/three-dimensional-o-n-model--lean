module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Closing
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Same

/-! The third moment with two marks of one scale: the bound of the cost near the diagonal, and
the integral of the inverse square of the distance of the two marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Tensor (corner)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {q₀ b : Space} {κ δ : ℝ} {L R : ℕ}

theorem closeLoss_comm (L R : ℕ) (y z : Space) : closeLoss L R y z = closeLoss L R z y := by
  rw [closeLoss,closeLoss,Growth.radius_comm]

/-- Points of which only the last two may be close. -/
structure Loosely (D Λ : ℝ) (b x y z : Space) : Prop where
  size : ‖b‖ ≤ Λ ∧ ‖x‖ ≤ Λ ∧ ‖y‖ ≤ Λ ∧ ‖z‖ ≤ Λ
  origin : D ≤ ‖b‖ ∧ D ≤ ‖x‖ ∧ D ≤ ‖y‖ ∧ D ≤ ‖z‖
  far : D ≤ ‖b - x‖ ∧ D ≤ ‖b - y‖ ∧ D ≤ ‖b - z‖
  single : D ≤ ‖x - y‖ ∧ D ≤ ‖x - z‖

/-- The atoms of one order of the third moment. -/
def orderAtoms (R : ℕ) (b m u v : Space) : Fin 5 → Atom := ![.site false (corner R (0:Space)),
  .site false (corner R b),.pole false (corner R m),.pole true (corner R u),.pole true (corner R v)]

theorem orderAtoms_weight (R : ℕ) (b m u v : Space) (k : Fin 5) :
    (orderAtoms R b m u v k).weight ≤ 1 := by
  fin_cases k <;> simp [orderAtoms,Atom.weight,Atom.site]

theorem orderAtoms_region (R : ℕ) (b m u v : Space) (k : Fin 5) :
    ∀ t ∈ (orderAtoms R b m u v k).region, t = corner R (![0,b,m,u,v] k) := by
  intro t ht
  fin_cases k
  · exact Finset.mem_singleton.mp (Finsupp.support_single_subset ht)
  · exact Finset.mem_singleton.mp (Finsupp.support_single_subset ht)
  · exact Finset.mem_singleton.mp ht
  · exact Finset.mem_singleton.mp ht
  · exact Finset.mem_singleton.mp ht

theorem orderAtoms_mean (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R : ℕ) (b m u v : Space) :
    mean i j ν R (List.ofFn (orderAtoms R b m u v)) = Growth.table i j ν
      {corner R u,corner R u,corner R v,corner R v} {corner R (0:Space),corner R b,corner R m,corner R m} /
        (double i j ν R ^ 3 * axial i j ν R) := by
  rw [← mean_order h hij]
  simp [orderAtoms,List.ofFn_succ]

/-- The distances of five points from the list of the pairs. -/
theorem five_far {D : ℝ} {c : Fin 5 → Space} {P : Fin 5 → Fin 5 → Prop}
    (h : ∀ k l, k < l → P k l ∨ D ≤ ‖c k - c l‖) (k l : Fin 5) (hkl : k ≠ l) (h1 : ¬ P k l)
    (h2 : ¬ P l k) : D ≤ ‖c k - c l‖ := by
  rcases lt_or_gt_of_ne hkl with h3 | h3
  · exact (h k l h3).resolve_left h1
  · rw [norm_sub_rev]
    exact (h l k h3).resolve_left h2

theorem five_pairs {D : ℝ} {p₀ p₁ p₂ p₃ p₄ : Space} {P : Fin 5 → Fin 5 → Prop}
    (h01 : P 0 1 ∨ D ≤ ‖p₀ - p₁‖) (h02 : P 0 2 ∨ D ≤ ‖p₀ - p₂‖) (h03 : P 0 3 ∨ D ≤ ‖p₀ - p₃‖)
    (h04 : P 0 4 ∨ D ≤ ‖p₀ - p₄‖) (h12 : P 1 2 ∨ D ≤ ‖p₁ - p₂‖) (h13 : P 1 3 ∨ D ≤ ‖p₁ - p₃‖)
    (h14 : P 1 4 ∨ D ≤ ‖p₁ - p₄‖) (h23 : P 2 3 ∨ D ≤ ‖p₂ - p₃‖) (h24 : P 2 4 ∨ D ≤ ‖p₂ - p₄‖)
    (h34 : P 3 4 ∨ D ≤ ‖p₃ - p₄‖) (k l : Fin 5) (hkl : k < l) :
    P k l ∨ D ≤ ‖(![p₀,p₁,p₂,p₃,p₄] : Fin 5 → Space) k - ![p₀,p₁,p₂,p₃,p₄] l‖ := by
  fin_cases k <;> fin_cases l <;> first
    | exact absurd hkl (by decide)
    | assumption

/-- The third moment near the diagonal. -/
theorem cost_close (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    {D Λ : ℝ} (hD : 0 < D) (hΛ : 0 ≤ Λ) {L : ℕ} (hL : Λ + 1 ≤ L) (hDL : D ≤ 2 * L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ b x y z : Space, Loosely D Λ b x y z →
      cost i j ν R 0 b x y z ≤ C * closeLoss L R y z := by
  have hL1 : 1 ≤ L := by
    have : (1:ℝ) ≤ L := by linarith
    exact_mod_cast this
  obtain ⟨C,hC,h1⟩ := close_word h hij hf hD hL1 hL hDL
  refine ⟨C,hC,h1.mono fun R hR b x y z hP => ?_⟩
  obtain ⟨⟨s1,s2,s3,s4⟩,⟨o1,o2,o3,o4⟩,⟨f1,f2,f3⟩,⟨g1,g2⟩⟩ := hP
  have z0 : ‖(0:Space)‖ ≤ Λ := by rwa [norm_zero]
  have oo {p : Space} (hp : D ≤ ‖p‖) : D ≤ ‖(0:Space) - p‖ := by rwa [zero_sub,norm_neg]
  have rr {p q : Space} (hp : D ≤ ‖p - q‖) : D ≤ ‖q - p‖ := by rwa [norm_sub_rev]
  have t (m u v : Space) (k l : Fin 5) (hkl : k ≠ l) (hs : ‖m‖ ≤ Λ ∧ ‖u‖ ≤ Λ ∧ ‖v‖ ≤ Λ)
      (hd : ∀ a c : Fin 5, a < c → ((a = k ∧ c = l) ∨ (a = l ∧ c = k)) ∨
        D ≤ ‖(![0,b,m,u,v] : Fin 5 → Space) a - ![0,b,m,u,v] c‖) :
      Growth.table i j ν {corner R u,corner R u,corner R v,corner R v}
        {corner R (0:Space),corner R b,corner R m,corner R m} / (double i j ν R ^ 3 * axial i j ν R) ≤
          C * closeLoss L R ((![0,b,m,u,v] : Fin 5 → Space) k) ((![0,b,m,u,v] : Fin 5 → Space) l) := by
    have h2 := hR (orderAtoms R b m u v) ![0,b,m,u,v] k l hkl (orderAtoms_weight R b m u v)
      (orderAtoms_region R b m u v) (by
        intro a
        fin_cases a
        · exact z0
        · exact s1
        · exact hs.1
        · exact hs.2.1
        · exact hs.2.2) (fun a c hac h3 h4 => five_far hd a c hac (by tauto) (by tauto))
    rw [orderAtoms_mean h hij] at h2
    exact (le_abs_self _).trans h2
  have t1 := t x y z 3 4 (by decide) ⟨s2,s3,s4⟩ (five_pairs (.inr (oo o1)) (.inr (oo o2)) (.inr (oo o3))
    (.inr (oo o4)) (.inr f1) (.inr f2) (.inr f3) (.inr g1) (.inr g2) (.inl (.inl ⟨rfl,rfl⟩)))
  have t2 := t y x z 2 4 (by decide) ⟨s3,s2,s4⟩ (five_pairs (.inr (oo o1)) (.inr (oo o3)) (.inr (oo o2))
    (.inr (oo o4)) (.inr f2) (.inr f1) (.inr f3) (.inr (rr g1)) (.inl (.inl ⟨rfl,rfl⟩)) (.inr g2))
  have t3 := t z x y 4 2 (by decide) ⟨s4,s2,s3⟩ (five_pairs (.inr (oo o1)) (.inr (oo o4)) (.inr (oo o2))
    (.inr (oo o3)) (.inr f3) (.inr f1) (.inr f2) (.inr (rr g2)) (.inl (.inr ⟨rfl,rfl⟩)) (.inr g1))
  change _ ≤ C * closeLoss L R y z at t1
  change _ ≤ C * closeLoss L R y z at t2
  change _ ≤ C * closeLoss L R y z at t3
  have h0 : 0 ≤ C * closeLoss L R y z := mul_nonneg hC.le (sq_nonneg _)
  rw [cost,third,div_right_comm,div_le_iff₀ (by norm_num : (0:ℝ) < 8),add_div,add_div]
  linarith

/-- The inverse square is integrable near its pole. -/
theorem integrable_ball_inv_sq (r : ℝ) :
    IntegrableOn (fun x : Space => (‖x‖⁻¹) ^ 2) (Metric.ball 0 r) := by
  refine (integrableOn_fun_norm_addHaar (volume : Measure Space) (f := fun t => (t⁻¹) ^ 2)
    (r := r)).mpr ?_
  rw [finrank_euclideanSpace_fin]
  refine (integrableOn_congr_fun (f := fun _ => (1:ℝ)) (fun t ht => ?_) measurableSet_Ioo).mp
    (integrableOn_const (by simp) (by simp))
  have : t ≠ 0 := ht.1.ne'
  simp only [smul_eq_mul]
  field_simp

/-- The mean inverse square of the distance to a mark at scale one. -/
theorem grain_inverse : ∃ K : ℝ, 0 < K ∧ ∀ ξ : Space,
    Integrable (fun ζ => grain ζ * (‖ξ - ζ‖⁻¹) ^ 2) ∧ ∫ ζ, grain ζ * (‖ξ - ζ‖⁻¹) ^ 2 ≤ K := by
  obtain ⟨G,hG⟩ := (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Space) 2)
    fun ξ hξ => mem_closedBall_zero_iff.mpr (grain_shell hξ).2).exists_bound_of_continuous
      continuous_grain
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  let f : Space → ℝ := (Metric.ball (0:Space) 1).indicator fun x => (‖x‖⁻¹) ^ 2
  have hf : Integrable f := (integrable_ball_inv_sq 1).integrable_indicator measurableSet_ball
  have hf0 (x : Space) : 0 ≤ f x := Set.indicator_nonneg (fun _ _ => by positivity) x
  refine ⟨G * (∫ x, f x) + 1,add_pos_of_nonneg_of_pos (mul_nonneg hG0 (integral_nonneg hf0)) one_pos,
    fun ξ => ?_⟩
  have h1 : Integrable fun ζ => f (ξ - ζ) := hf.comp_sub_left ξ
  have h2 : ∀ ζ, grain ζ * (‖ξ - ζ‖⁻¹) ^ 2 ≤ G * f (ξ - ζ) + grain ζ := fun ζ => by
    have g0 := grain_nonneg ζ
    have g1 : grain ζ ≤ G := (le_abs_self _).trans (hG ζ)
    by_cases h3 : ξ - ζ ∈ Metric.ball (0:Space) 1
    · have h4 : f (ξ - ζ) = (‖ξ - ζ‖⁻¹) ^ 2 := Set.indicator_of_mem h3 _
      rw [h4]
      have : grain ζ * (‖ξ - ζ‖⁻¹) ^ 2 ≤ G * (‖ξ - ζ‖⁻¹) ^ 2 := by gcongr
      linarith
    · have h4 : f (ξ - ζ) = 0 := Set.indicator_of_notMem h3 _
      rw [mem_ball_zero_iff,not_lt] at h3
      have h5 : (‖ξ - ζ‖⁻¹) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h3)
      rw [h4]
      nlinarith
  have h3 : Integrable fun ζ => G * f (ξ - ζ) + grain ζ := (h1.const_mul G).add integrable_grain
  have h4 : Integrable fun ζ => grain ζ * (‖ξ - ζ‖⁻¹) ^ 2 := by
    refine h3.mono' (continuous_grain.measurable.mul (by fun_prop)).aestronglyMeasurable
      (.of_forall fun ζ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (grain_nonneg ζ) (by positivity))]
    exact h2 ζ
  refine ⟨h4,(integral_mono h4 h3 h2).trans_eq ?_⟩
  rw [integral_add (h1.const_mul G) integrable_grain,integral_const_mul,integral_grain,
    integral_sub_left_eq_self f]

/-- The mean price of two marks of one scale, for a fixed position of the first one. -/
theorem crowding_mean : ∃ K : ℝ, 0 < K ∧ ∀ (q₀ b : Space) (κ δ : ℝ) (k : ℕ), Steps q₀ b κ δ →
    ∀ y : Space, Integrable (fun z => crowding (rung κ δ k) y z) (shellLaw q₀ κ δ k) ∧
      ∫ z, crowding (rung κ δ k) y z ∂shellLaw q₀ κ δ k ≤ K := by
  obtain ⟨K,hK,h1⟩ := grain_inverse
  refine ⟨2 + 2 * K,by positivity,fun q₀ b κ δ k hS y => ?_⟩
  have hr := hS.rung_pos k
  set r := rung κ δ k
  let c : Space := if k = 0 then q₀ else 0
  have hc (z : Space) : crowding r y z ≤ 2 + 2 * (r * ‖y - z‖⁻¹) ^ 2 := by
    unfold crowding
    nlinarith [sq_nonneg (r * ‖y - z‖⁻¹ - 1)]
  have h0 (z : Space) : 0 ≤ crowding r y z := by unfold crowding; positivity
  have h2 (ξ : Space) : r * ‖y - (c + r • ξ)‖⁻¹ = ‖r⁻¹ • (y - c) - ξ‖⁻¹ := by
    have h3 : y - (c + r • ξ) = r • (r⁻¹ • (y - c) - ξ) := by
      rw [smul_sub,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
      abel
    rw [h3,norm_smul,Real.norm_of_nonneg hr.le,mul_inv,← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]
  have h3 : Integrable (fun z => (r * ‖y - z‖⁻¹) ^ 2) (shellLaw q₀ κ δ k) := by
    unfold shellLaw dust
    rw [(dust_embedding _ hr.ne').integrable_map_iff,integrable_withDensity_iff_integrable_smul'
      continuous_grain.measurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine (h1 (r⁻¹ • (y - c))).1.congr (.of_forall fun ξ => ?_)
    simp only [Function.comp_apply,ENNReal.toReal_ofReal (grain_nonneg ξ),smul_eq_mul]
    rw [← h2]
  have h4 : ∫ z, (r * ‖y - z‖⁻¹) ^ 2 ∂shellLaw q₀ κ δ k ≤ K := by
    unfold shellLaw
    rw [dust_integral _ hr.ne']
    refine le_of_eq_of_le (integral_congr_ae (.of_forall fun ξ => ?_)) (h1 (r⁻¹ • (y - c))).2
    simp only
    rw [← h2]
  have h5 : Integrable (fun z => 2 + 2 * (r * ‖y - z‖⁻¹) ^ 2) (shellLaw q₀ κ δ k) :=
    (integrable_const _).add (h3.const_mul 2)
  have h6 : Integrable (fun z => crowding r y z) (shellLaw q₀ κ δ k) := by
    refine h5.mono' (by unfold crowding; fun_prop) (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (h0 z)]
    exact hc z
  refine ⟨h6,(integral_mono h6 h5 hc).trans ?_⟩
  rw [integral_add (integrable_const _) (h3.const_mul 2),integral_const_mul,integral_const,
    probReal_univ,one_smul]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
