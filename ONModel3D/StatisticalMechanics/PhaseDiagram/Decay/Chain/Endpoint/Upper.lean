module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Bound

/-! The two-point function of the residues is of the order of the inverse distance at all
distances, and by the inequality of tensor/star.md the three-point function is of the
order of the product of the two inverse distances. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem pair_nonneg (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R : ℕ) (a b x y : Site) :
    0 ≤ mean i j ν R [.site false a,.site true b,.pole true x,.pole false y] := by
  rw [mean_pair h hij]
  exact div_nonneg (Growth.Chain.table_nonneg hij h _ _)
    (mul_nonneg (sq_nonneg _) (Growth.axial_pos h hij R).le)

theorem link_bound (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hr : Regular i j ν) (hn : Null i j ν) (he : Expansion i j ν) (hp : Positive i j ν)
    (hk : Constant i j ν) (hx : Exclude i j ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p q : Space) (r ε : ℝ) (L : ℕ), 0 < ε → 64 * ε ≤ r → Far r p q →
      2 * (‖p‖ + ‖q‖) + r < L → ∀ᶠ R in atTop, |link i j ν L ε R p q| ≤ C * ‖p - q‖⁻¹ := by
  obtain ⟨C,hC,h1⟩ := pair_uniform h hij hf hr hn he hp
  obtain ⟨K,hK,h2⟩ := bare_bound h hij hf hr hn he hp
  refine ⟨64 * C + K + 1,by positivity,fun p q r ε L hε hrε hpq hL => ?_⟩
  have hr0 : 0 < r := by linarith
  have hne := hpq.ne hr0
  set d := ‖p - q‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let a : Space := (2:ℝ) • p - q
  let b : Space := (2:ℝ) • q - p
  have sa (k : Fin 3) : a k = 2 * p k - q k := rfl
  have sb (k : Fin 3) : b k = 2 * q k - p k := rfl
  have key (m : ℝ) (hm : 1 ≤ |m|) (u v : Space) (huv : ∀ k, u k - v k = m * (p k - q k)) :
      Far r u v ∧ d ≤ ‖u - v‖ ∧ ‖u - v‖ = |m| * d := by
    have e : u - v = m • (p - q) := by
      ext k
      exact huv k
    have e2 : ‖u - v‖ = |m| * d := by rw [e,norm_smul,Real.norm_eq_abs]
    refine ⟨fun k => ?_,?_,e2⟩
    · rw [huv,abs_mul]
      exact (hpq k).trans_le (le_mul_of_one_le_left (abs_nonneg _) hm)
    · rw [e2]
      exact le_mul_of_one_le_left hd.le hm
  obtain ⟨f1,g1,n1⟩ := key 3 (by norm_num) a b fun k => by rw [sa,sb]; ring
  obtain ⟨f2,g2,n2⟩ := key 1 (by norm_num) a p fun k => by rw [sa]; ring
  obtain ⟨f3,g3,-⟩ := key 2 (by norm_num) a q fun k => by rw [sa]; ring
  obtain ⟨f4,g4,-⟩ := key (-2) (by norm_num) b p fun k => by rw [sb]; ring
  obtain ⟨f5,g5,n5⟩ := key (-1) (by norm_num) b q fun k => by rw [sb]; ring
  have La : ‖a‖ + r < L := by
    have := norm_sub_le ((2:ℝ) • p) q
    rw [norm_smul,Real.norm_of_nonneg zero_le_two] at this
    linarith [norm_nonneg q]
  have Lb : ‖b‖ + r < L := by
    have := norm_sub_le ((2:ℝ) • q) p
    rw [norm_smul,Real.norm_of_nonneg zero_le_two] at this
    linarith [norm_nonneg p]
  have h3 := leg_pair he hk hx hn hε hrε La Lb (by linarith [norm_nonneg p,norm_nonneg q])
    (by linarith [norm_nonneg p,norm_nonneg q]) f1 f2 f3 f4 f5 hpq
  have h4 := Metric.tendsto_nhds.mp h3 (d⁻¹ ^ 3) (by positivity)
  have e {u v : Space} (hf : Far r u v) (hg : d ≤ ‖u - v‖) :
      ∀ᶠ R : ℕ in atTop, d / 4 * R ≤ dist (corner R u) (corner R v) := by
    filter_upwards [corner_dist (hf.ne hr0)] with R hR
    refine le_trans ?_ hR
    gcongr
  filter_upwards [h4,h1 (d / 4) (by positivity),h2 p q hne,e f1 g1,e f2 g2,e f3 g3,e f4 g4,e f5 g5,
    e hpq le_rfl] with R h5 h6 h7 c1 c2 c3 c4 c5 c6
  have h8 := h6 _ _ _ _ c1 c2 c3 c4 c5 c6
  have h9 := pair_nonneg h hij R (corner R a) (corner R b) (corner R p) (corner R q)
  change read i j ν [.spot false a,.spot true b,.pole true p,.pole false q] R ≤ _ at h8
  change 0 ≤ read i j ν [.spot false a,.spot true b,.pole true p,.pole false q] R at h9
  have h10 := bare_nonneg h hij R p q
  rw [dist_zero_right,Real.norm_eq_abs,abs_lt,n1,n2,n5] at h5
  norm_num at h5
  have hi : 0 < d⁻¹ := inv_pos.mpr hd
  have h11 : C / (d / 4) ^ 3 = 64 * C * d⁻¹ ^ 3 := by field_simp; norm_num
  have h12 : K / ‖p - q‖ ^ 2 = K * d⁻¹ ^ 2 := by rw [inv_pow]; rfl
  rw [h11] at h8
  rw [h12] at h7
  have h13 : 0 ≤ d⁻¹ * bare i j ν R p q := by positivity
  have h14 : d⁻¹ * bare i j ν R p q ≤ K * d⁻¹ ^ 3 := by
    calc _ ≤ d⁻¹ * (K * d⁻¹ ^ 2) := by gcongr
      _ = _ := by ring
  have h15 : |d⁻¹ * d⁻¹ * link i j ν L ε R p q| ≤ (64 * C + K + 1) * d⁻¹ ^ 3 := by
    rw [abs_le]
    simp only [inv_pow] at h5 h8 h14 ⊢
    constructor <;> nlinarith [h5.1,h5.2]
  rw [abs_mul,abs_of_pos (by positivity)] at h15
  refine le_of_mul_le_mul_left (h15.trans_eq ?_) (by positivity : 0 < d⁻¹ * d⁻¹)
  ring

/-- The inequality of tensor/star.md with two negative double labels. -/
theorem star_two (hs : Star i j ν) {p q q' : Space} {r ε : ℝ} {L : ℕ} (hε : 0 < ε)
    (hrε : 2 * ε ≤ r) (h1 : Far r p q) (h2 : Far r p q') (h3 : Far r q q') (Lp : ‖p‖ + r < L)
    (Lq : ‖q‖ + r < L) (Lq' : ‖q'‖ + r < L) (u v η : ℝ) (hη : 0 < η) : ∀ᶠ R in atTop,
      4 * coefficient i j ν R * (u + v) ^ 2 - 2 / coefficient i j ν R * (u + v) *
        (u * (‖p - q‖ * link i j ν L ε R p q) + v * (‖p - q'‖ * link i j ν L ε R p q')) +
        ((u * ‖p - q‖) ^ 2 * bare i j ν R p q + (v * ‖p - q'‖) ^ 2 * bare i j ν R p q') /
          coefficient i j ν R + u * v * (‖p - q‖ * ‖p - q'‖ * fork i j ν L ε R p q q') /
            coefficient i j ν R ^ 2 ≤ η := by
  have hr0 : 0 < r := by linarith
  have hc : ∀ k l : Fin 2, k ≠ l → Far r (![q,q'] k) (![q,q'] l) :=
    (Place.two hr0 Lp Lq Lq' h1 h2 h3).far
  have ha : ∀ k : Fin 2, Far r p (![q,q'] k) := (Place.two hr0 Lp Lq Lq' h1 h2 h3).away
  have hd : ‖p - q‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (h1.ne hr0))
  have hd' : ‖p - q'‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (h2.ne hr0))
  have hne {x y : Space} (h : Far r x y) (a : Fin 3) : x a ≠ y a := fun e => by
    have := h a
    rw [e,sub_self,abs_zero] at this
    linarith
  have h := hs 2 p ![q,q'] ![u * ‖p - q‖,v * ‖p - q'‖] r ε L hε hrε
    ⟨fun k => (ha k).apart hr0,fun k l hkl => (hc k l hkl).apart hr0,⟨0,fun k => hne (ha k) 0⟩,
      fun k => ⟨0,(hne (ha k) 0).symm,fun l hl => hne (hc k l hl.symm) 0⟩⟩ Lp
    (Place.two hr0 Lp Lq Lq' h1 h2 h3).bound η hη
  filter_upwards [h] with R h4
  refine le_trans (le_of_eq ?_) h4
  simp only [star,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,lt_irrefl,ite_false,
    Fin.zero_lt_one,ite_true,show ¬ (1 : Fin 2) < 0 by decide,zero_add,add_zero]
  rw [mul_inv_cancel_right₀ hd,mul_inv_cancel_right₀ hd']
  simp only [link,bare,fork]
  ring

theorem fork_bound (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hr : Regular i j ν) (hn : Null i j ν) (he : Expansion i j ν) (hp : Positive i j ν)
    (hk : Constant i j ν) (hx : Exclude i j ν) (hs : Star i j ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p q q' : Space) (r ε : ℝ) (L : ℕ), 0 < ε → 64 * ε ≤ r → Far r p q →
      Far r p q' → Far r q q' → 2 * (‖p‖ + ‖q‖) + r < L → 2 * (‖p‖ + ‖q'‖) + r < L →
        ∀ᶠ R in atTop, |fork i j ν L ε R p q q'| ≤ C * (‖p - q‖⁻¹ * ‖p - q'‖⁻¹) := by
  obtain ⟨C,hC,h1⟩ := link_bound h hij hf hr hn he hp hk hx
  obtain ⟨a,b,ha,hab⟩ := hp
  refine ⟨b ^ 2 + 8 * b * C + 1,?_,fun p q q' r ε L hε hrε f1 f2 f3 hL hL' => ?_⟩
  · obtain ⟨R,h2,h3⟩ := hab.exists
    have : 0 < b := by linarith
    positivity
  have hr0 : 0 < r := by linarith
  have hd : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (f1.ne hr0))
  have hd' : 0 < ‖p - q'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (f2.ne hr0))
  have hst := star_two hs hε (by linarith) f1 f2 f3 (by linarith [norm_nonneg p,norm_nonneg q])
    (by linarith [norm_nonneg p,norm_nonneg q]) (by linarith [norm_nonneg p,norm_nonneg q'])
  filter_upwards [hab,h1 p q r ε L hε hrε f1 hL,h1 p q' r ε L hε hrε f2 hL',hst 1 1 1 one_pos,
    hst 1 (-1) 1 one_pos] with R ⟨h2,h3⟩ h4 h5 h6 h7
  have hb := bare_nonneg h hij R p q
  have hb' := bare_nonneg h hij R p q'
  set α := coefficient i j ν R
  have hα : 0 < α := ha.trans_le h2
  set F := ‖p - q‖ * ‖p - q'‖ * fork i j ν L ε R p q q'
  have l1 : |‖p - q‖ * link i j ν L ε R p q| ≤ C := by
    rw [abs_mul,abs_of_pos hd]
    calc _ ≤ ‖p - q‖ * (C * ‖p - q‖⁻¹) := by gcongr
      _ = C := by field_simp
  have l2 : |‖p - q'‖ * link i j ν L ε R p q'| ≤ C := by
    rw [abs_mul,abs_of_pos hd']
    calc _ ≤ ‖p - q'‖ * (C * ‖p - q'‖⁻¹) := by gcongr
      _ = C := by field_simp
  set l := ‖p - q‖ * link i j ν L ε R p q
  set l' := ‖p - q'‖ * link i j ν L ε R p q'
  have p1 : 0 ≤ ((1 * ‖p - q‖) ^ 2 * bare i j ν R p q + (1 * ‖p - q'‖) ^ 2 * bare i j ν R p q') / α := by
    positivity
  have p2 : 0 ≤ ((1 * ‖p - q‖) ^ 2 * bare i j ν R p q + (-1 * ‖p - q'‖) ^ 2 * bare i j ν R p q') / α := by
    positivity
  have h8 : F / α ^ 2 ≤ 1 + 4 / α * (2 * C) := by
    have h9 : 4 / α * (l + l') ≤ 4 / α * (2 * C) := by
      gcongr
      linarith [(abs_le.mp l1).2,(abs_le.mp l2).2]
    have h10 : 2 / α * (1 + 1) * (1 * l + 1 * l') = 4 / α * (l + l') := by ring
    rw [h10] at h6
    have h11 : 0 ≤ 4 * α * (1 + 1) ^ 2 := by positivity
    have h12 : 1 * 1 * F / α ^ 2 = F / α ^ 2 := by ring
    rw [h12] at h6
    linarith
  have h9 : -1 ≤ F / α ^ 2 := by
    have h10 : (1:ℝ) + -1 = 0 := by norm_num
    rw [h10] at h7
    have h11 : 1 * -1 * F / α ^ 2 = -(F / α ^ 2) := by ring
    rw [h11] at h7
    norm_num at h7 p2
    linarith
  have h10 : |F| ≤ b ^ 2 + 8 * b * C + 1 := by
    rw [div_le_iff₀ (by positivity)] at h8
    rw [le_div_iff₀ (by positivity)] at h9
    have h11 : (1 + 4 / α * (2 * C)) * α ^ 2 = α ^ 2 + 8 * α * C := by field_simp; ring
    rw [h11] at h8
    have h12 : α ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hα.le h3 2
    have h13 : α * C ≤ b * C := by gcongr
    have h14 : 0 ≤ b * C := mul_nonneg (hα.le.trans h3) hC.le
    rw [abs_le]
    constructor <;> nlinarith
  rw [abs_mul,abs_of_pos (mul_pos hd hd')] at h10
  rw [← mul_inv,← div_eq_mul_inv,le_div_iff₀ (mul_pos hd hd'),mul_comm]
  exact h10

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
