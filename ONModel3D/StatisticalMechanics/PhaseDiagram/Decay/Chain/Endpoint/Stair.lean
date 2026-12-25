module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Dust
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Middle
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Positive.Result
public import Mathlib.Probability.Independence.Basic

/-! Independent marks on a stair of scales: the mark `k` has the scale `κ (δ / 2) ^ k` around the
origin, and the mark zero lies around a given point. Almost surely the marks are in general
position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open MeasureTheory ProbabilityTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)

section Marginal

variable {n : ℕ} {μ : Fin n → Measure Space} [∀ k, IsProbabilityMeasure (μ k)]

theorem map_one (k : Fin n) : (Measure.pi μ).map (fun q => q k) = μ k :=
  (measurePreserving_eval μ k).map_eq

theorem map_two {k l : Fin n} (h : k ≠ l) :
    (Measure.pi μ).map (fun q => (q k,q l)) = (μ k).prod (μ l) := by
  have h1 := iIndepFun_pi (μ := μ) (X := fun _ x => x) fun _ => aemeasurable_id
  have h2 := (h1.indepFun h).map_prod_eq_prod_map_map (measurable_pi_apply k).aemeasurable
    (measurable_pi_apply l).aemeasurable
  rwa [map_one,map_one] at h2

theorem map_three {k l m : Fin n} (h1 : k ≠ l) (h2 : k ≠ m) (h3 : l ≠ m) :
    (Measure.pi μ).map (fun q => (q k,q l,q m)) = (μ k).prod ((μ l).prod (μ m)) := by
  have h4 := iIndepFun_pi (μ := μ) (X := fun _ x => x) fun _ => aemeasurable_id
  have h5 := ((h4.indepFun_prodMk (fun k => measurable_pi_apply k) l m k h1.symm h2.symm).symm
    ).map_prod_eq_prod_map_map (measurable_pi_apply k).aemeasurable
      ((measurable_pi_apply l).prodMk (measurable_pi_apply m)).aemeasurable
  rwa [map_one,map_two h3] at h5

end Marginal

variable {q₀ b : Space} {κ δ ε : ℝ} {n : ℕ}

/-- The scale of the mark `k`. -/
def rung (κ δ : ℝ) (k : ℕ) : ℝ := κ * (δ / 2) ^ k

/-- The law of the mark `k`. -/
def shellLaw (q₀ : Space) (κ δ : ℝ) (k : ℕ) : Measure Space :=
  dust (if k = 0 then q₀ else 0) (rung κ δ k)

instance (q₀ : Space) (κ δ : ℝ) (k : ℕ) : IsProbabilityMeasure (shellLaw q₀ κ δ k) := by
  unfold shellLaw
  infer_instance

/-- The joint law of the marks. -/
def stair (q₀ : Space) (κ δ : ℝ) (n : ℕ) : Measure (Fin n → Space) :=
  Measure.pi fun k => shellLaw q₀ κ δ k

instance (q₀ : Space) (κ δ : ℝ) (n : ℕ) : IsProbabilityMeasure (stair q₀ κ δ n) := by
  unfold stair
  infer_instance

/-- The parameters of the stair and the far end. -/
structure Steps (q₀ b : Space) (κ δ : ℝ) : Prop where
  top : 0 < κ
  pos : 0 < δ
  small : δ ≤ 1 / 8
  base : 3 * κ ≤ ‖q₀‖
  away : 2 * ‖q₀‖ ≤ δ * ‖b‖
  split : ∀ a : Fin 3, b a ≠ 0

theorem Steps.rung_pos (h : Steps q₀ b κ δ) (k : ℕ) : 0 < rung κ δ k := by
  have h1 := h.top
  have h2 := h.pos
  unfold rung
  positivity

theorem Steps.rung_le (h : Steps q₀ b κ δ) {k l : ℕ} (hkl : l < k) :
    2 * rung κ δ k ≤ δ * rung κ δ l := by
  have h1 := h.top
  have h2 := h.pos
  have h3 := h.small
  have h4 : (δ / 2) ^ k ≤ (δ / 2) ^ (l + 1) :=
    pow_le_pow_of_le_one (by positivity) (by linarith) hkl
  calc 2 * rung κ δ k ≤ 2 * (κ * (δ / 2) ^ (l + 1)) := by unfold rung; gcongr
    _ = _ := by unfold rung; rw [pow_succ]; ring

theorem Steps.rung_anti (h : Steps q₀ b κ δ) {k l : ℕ} (hkl : l ≤ k) : rung κ δ k ≤ rung κ δ l := by
  have h1 := h.top
  have h2 := h.pos
  have h3 := h.small
  unfold rung
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) (by linarith) hkl) h1.le

/-- The good configurations. -/
structure Stepped (q₀ b : Space) (κ δ : ℝ) (q : Fin n → Space) : Prop where
  shell : ∀ k : Fin n, rung κ δ k ≤ ‖q k - if (k : ℕ) = 0 then q₀ else 0‖ ∧
    ‖q k - if (k : ℕ) = 0 then q₀ else 0‖ ≤ 2 * rung κ δ k
  zero : ∀ k a, q k a ≠ 0
  far : ∀ k a, q k a ≠ b a
  split : ∀ k l, k ≠ l → ∀ a, q k a ≠ q l a

theorem plane_null (a : Fin 3) (t : ℝ) : ∀ᵐ y : Space, y a ≠ t := by
  let e : Space := EuclideanSpace.single a t
  let P : Space →L[ℝ] ℝ := EuclideanSpace.proj a
  have h1 : (LinearMap.ker P.toLinearMap) ≠ ⊤ := fun h => by
    have : EuclideanSpace.single a (1:ℝ) ∈ LinearMap.ker P.toLinearMap := h ▸ Submodule.mem_top
    have h2 : P (EuclideanSpace.single a (1:ℝ)) = 0 := LinearMap.mem_ker.mp this
    simp [P] at h2
  have h2 := Measure.addHaar_submodule (volume : Measure Space) _ h1
  have h3 := measure_preimage_add_right (volume : Measure Space) (-e) (LinearMap.ker P.toLinearMap)
  rw [h2] at h3
  refine measure_mono_null (fun y hy => ?_) h3
  have hy' : y a = t := by simpa using hy
  change P (y + -e) = 0
  simp [P,e,hy']

theorem Steps.good (h : Steps q₀ b κ δ) (n : ℕ) : ∀ᵐ q ∂stair q₀ κ δ n, Stepped q₀ b κ δ q := by
  have hv (k : ℕ) : shellLaw q₀ κ δ k ≪ volume := dust_volume _ (h.rung_pos k).ne'
  have ev (k : Fin n) : MeasurePreserving (fun q : Fin n → Space => q k) (stair q₀ κ δ n)
      (shellLaw q₀ κ δ k) := measurePreserving_eval _ k
  have h1 : ∀ᵐ q ∂stair q₀ κ δ n, ∀ k : Fin n, rung κ δ k ≤ ‖q k - if (k : ℕ) = 0 then q₀ else 0‖ ∧
      ‖q k - if (k : ℕ) = 0 then q₀ else 0‖ ≤ 2 * rung κ δ k :=
    ae_all_iff.mpr fun k => (ev k).quasiMeasurePreserving.ae (dust_shell _ (h.rung_pos k))
  have h2 (k : Fin n) (a : Fin 3) (t : ℝ) : ∀ᵐ q ∂stair q₀ κ δ n, q k a ≠ t :=
    (ev k).quasiMeasurePreserving.ae ((hv k).ae_le (plane_null a t))
  have h3 (k l : Fin n) (hkl : k ≠ l) : ∀ᵐ q ∂stair q₀ κ δ n, ∀ a, q k a ≠ q l a := by
    have h4 : MeasurePreserving (fun q : Fin n → Space => (q k,q l)) (stair q₀ κ δ n)
        ((shellLaw q₀ κ δ k).prod (shellLaw q₀ κ δ l)) :=
      ⟨by fun_prop,map_two hkl⟩
    have h5 : ∀ᵐ p ∂(shellLaw q₀ κ δ k).prod (shellLaw q₀ κ δ l), ∀ a : Fin 3,
        p.1 a ≠ 0 ∧ p.2 a ≠ 0 ∧ p.1 a ≠ p.2 a := ((hv k).prod (hv l)).ae_le ae_generic
    exact h4.quasiMeasurePreserving.ae (h5.mono fun p hp a => (hp a).2.2)
  filter_upwards [h1,ae_all_iff.mpr fun k => ae_all_iff.mpr fun a => h2 k a 0,
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun a => h2 k a (b a),
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun l => ae_all_iff.mpr fun hkl => h3 k l hkl]
    with q g1 g2 g3 g4
  exact ⟨g1,g2,g3,g4⟩

variable {q : Fin n → Space} {L : ℕ} {k l m : Fin n}

theorem Stepped.low (hq : Stepped q₀ b κ δ q) (h : Steps q₀ b κ δ) (k : Fin n) :
    rung κ δ k ≤ ‖q k‖ := by
  have h1 := hq.shell k
  by_cases hk : (k : ℕ) = 0
  · simp only [hk,ite_true] at h1 ⊢
    have h2 := norm_sub_norm_le q₀ (q k)
    rw [norm_sub_rev] at h2
    have h3 : rung κ δ 0 = κ := by simp [rung]
    rw [h3] at h1 ⊢
    linarith [h.base]
  · simp only [hk,ite_false,sub_zero] at h1
    exact h1.1

theorem Stepped.high (hq : Stepped q₀ b κ δ q) (hk : (k : ℕ) ≠ 0) : ‖q k‖ ≤ 2 * rung κ δ k := by
  have h1 := hq.shell k
  simp only [hk,ite_false,sub_zero] at h1
  exact h1.2

theorem Stepped.below (hq : Stepped q₀ b κ δ q) (h : Steps q₀ b κ δ) (hkl : l < k) :
    ‖q k‖ ≤ δ * ‖q l‖ := by
  have hk : (k : ℕ) ≠ 0 := by
    have : (l : ℕ) < k := hkl
    omega
  exact (hq.high hk).trans ((h.rung_le hkl).trans
    (mul_le_mul_of_nonneg_left (hq.low h l) h.pos.le))

theorem Stepped.end_le (hq : Stepped q₀ b κ δ q) (h : Steps q₀ b κ δ) (k : Fin n) :
    ‖q k‖ ≤ δ * ‖b‖ := by
  refine le_trans ?_ h.away
  have h3 : rung κ δ 0 = κ := by simp [rung]
  by_cases hk : (k : ℕ) = 0
  · have h1 := (hq.shell k).2
    simp only [hk,ite_true,h3] at h1
    linarith [norm_le_norm_sub_add (q k) q₀,h.base,h.top]
  · have h1 := hq.high hk
    have h2 := h.rung_anti (Nat.zero_le (k : ℕ))
    rw [h3] at h2
    linarith [h.base,h.top]

theorem Stepped.gap (hq : Stepped q₀ b κ δ q) (h : Steps q₀ b κ δ) (hε : 0 < ε)
    (hε' : 8 * ε ≤ rung κ δ n) (hkl : k ≠ l) : 4 * ε < ‖q k - q l‖ := by
  wlog hlt : l < k generalizing k l
  · rw [norm_sub_rev]
    exact this hkl.symm (lt_of_le_of_ne (not_lt.mp hlt) hkl)
  have h1 := hq.below h hlt
  have h2 := hq.low h l
  have h3 := h.rung_anti l.isLt.le
  have h4 := norm_sub_norm_le (q l) (q k)
  rw [norm_sub_rev] at h4
  have h5 := h.small
  nlinarith

/-- The whole configuration is in general position. -/
theorem Stepped.posed (hq : Stepped q₀ b κ δ q) (h : Steps q₀ b κ δ) (hε : 0 < ε)
    (hε' : 8 * ε ≤ rung κ δ n) (hL : 4 * ‖b‖ + 3 * ε < L) : Posed L ε (0 :: b :: List.ofFn q) := by
  have hb : 0 < ‖b‖ := by
    by_contra! h1
    have := h.away
    have := mul_nonpos_of_nonneg_of_nonpos h.pos.le h1
    linarith [h.base,h.top]
  have hs := h.small
  have hle (k : Fin n) : ‖q k‖ ≤ 1 / 8 * ‖b‖ := (hq.end_le h k).trans (by gcongr)
  have hlo (k : Fin n) : 8 * ε ≤ ‖q k‖ := hε'.trans ((h.rung_anti k.isLt.le).trans (hq.low h k))
  have hbig : 24 * ε ≤ ‖b‖ := by
    have h1 := h.rung_anti (Nat.zero_le n)
    have h2 : rung κ δ 0 = κ := by simp [rung]
    rw [h2] at h1
    nlinarith [h.away,h.base]
  refine ⟨fun p hp => ?_,List.pairwise_cons.mpr ⟨fun p hp => ?_,List.pairwise_cons.mpr
    ⟨fun p hp => ?_,List.pairwise_ofFn.mpr fun k l hkl => ⟨hq.split k l hkl.ne,?_⟩⟩⟩⟩
  · simp only [List.mem_cons,List.mem_ofFn] at hp
    rcases hp with rfl | rfl | ⟨k,rfl⟩
    · rw [norm_zero]
      linarith
    · exact hL
    · linarith [hle k]
  · simp only [List.mem_cons,List.mem_ofFn] at hp
    rw [zero_sub,norm_neg]
    rcases hp with rfl | ⟨k,rfl⟩
    · exact ⟨fun a => (h.split a).symm,by linarith⟩
    · exact ⟨fun a => (hq.zero k a).symm,by linarith [hlo k]⟩
  · obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hp
    refine ⟨fun a => (hq.far k a).symm,?_⟩
    linarith [norm_sub_norm_le b (q k),hle k]
  · linarith [hq.gap h hε hε' hkl.ne]

theorem Stepped.graded (hq : Stepped q₀ b κ δ q) (h : Steps q₀ b κ δ) (h1 : m < k) (h2 : l < m) :
    Graded δ b (q k) (q m) (q l) :=
  ⟨h.small,(h.rung_pos k).trans_le (hq.low h k),hq.below h h1,hq.below h h2,hq.end_le h l⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
