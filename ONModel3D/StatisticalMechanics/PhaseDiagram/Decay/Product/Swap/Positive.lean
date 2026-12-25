module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Table
public import ONModel3D.StatisticalMechanics.BondTransform

/-! A balanced table of sites is strictly positive on a graph in which every ordered
pair of sites is joined by a positive coupling, large-charge/labelexchange.md. The
exponential of the interaction dominates a positive multiple of the conjugate table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Swap

open MeasureTheory
open StatisticalMechanics.LeeYang (prior)
open LayerBridge.Capacity (exchange continuous_exchange)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open FixedCenter.Large.Charge
open scoped ComplexConjugate InnerProductSpace

variable {I E : Type*} [Fintype I] [DecidableEq I] [Fintype E] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ}

/-- The window of one site. -/
def point (x : I) : I → ℝ := Pi.single x 1

omit [Fintype I] in
theorem point_nonneg (x : I) : 0 ≤ point x := Pi.single_nonneg.mpr zero_le_one

/-- The table of labels at sites. -/
def siteTable (u v : E → I) (J : E → ℝ) (i j : Fin N) (P M : Multiset I) : ℝ :=
  table u v J i j (P.map point) (M.map point)

theorem value_point (x : I) (σ : I → Spin N) : value i j (point x) σ = coord i j (σ x) := by
  rw [value, Finset.sum_eq_single x (fun y _ hy => by simp [point, hy]) (by simp)]
  simp [point]

/-- The part of the interaction which moves a unit of charge along one edge. -/
theorem bond_sub_mem (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (e : E) :
    bondMap N u v J - ((J e * (1 / 2) : ℝ) : ℂ) •
      (valueMap i j (point (v e)) * star (valueMap i j (point (u e)))) ∈
        cone ((plane hij).generator (B := I)) := by
  classical
  let p := plane hij
  let F (q : E × Fin N) : C(I → Spin N, ℂ) := ((J q.1 * p.weight 0 q.2 : ℝ) : ℂ) •
    (p.generator (B := I) (u q.1, p.swap q.2) * p.generator (v q.1, q.2))
  have hF : bondMap N u v J = ∑ q, F q := by
    ext σ
    change ((∑ e, J e * ⟪(σ (u e)).val, (σ (v e)).val⟫_ℝ : ℝ) : ℂ) = _
    rw [Complex.ofReal_sum, Fintype.sum_prod_type, ContinuousMap.sum_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ContinuousMap.sum_apply, Complex.ofReal_mul, ← p.turn.link_zero, ← Complex.ofReal_zero,
      p.link_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    change _ = ((J e * p.weight 0 c : ℝ) : ℂ) * _
    rw [Complex.ofReal_mul, mul_assoc]
    rfl
  have hw : p.weight 0 i = 1 / 2 := by
    norm_num [Pairing.weight, p, plane]
  have he : ((J e * (1 / 2) : ℝ) : ℂ) •
      (valueMap i j (point (v e)) * star (valueMap i j (point (u e)))) = F (e, i) := by
    ext σ
    change _ * (value i j (point (v e)) σ * conj (value i j (point (u e)) σ)) =
      ((J e * p.weight 0 i : ℝ) : ℂ) * (p.coordinate (p.swap i) (σ (u e)).val *
        p.generator (v e, i) σ)
    rw [value_point, value_point, hw, ← p.coordinate_conj, generator_coord,
      ← generator_coord hij (u e) σ, mul_comm (coord i j _)]
    rfl
  rw [he, hF, ← Finset.add_sum_erase _ F (Finset.mem_univ (e, i)), add_sub_cancel_left]
  exact (cone _).sum_mem fun q _ => smul_mem_cone ((cone _).mul_mem (mem_cone _ _) (mem_cone _ _))
    (mul_nonneg (hJ _) (p.weight_nonneg _ _))

omit [DecidableEq I] in
theorem labels_cons (f g : I → ℝ) (P M : Multiset (I → ℝ)) (σ : I → Spin N) :
    labels i j (f ::ₘ P) (g ::ₘ M) σ = value i j f σ * conj (value i j g σ) * labels i j P M σ := by
  simp only [labels, Multiset.map_cons, Multiset.prod_cons]
  ring

/-- A power of the interaction dominates a balanced table. -/
theorem pow_sub_label_mem (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e)
    (full : ∀ x y, ∃ e, u e = x ∧ v e = y ∧ 0 < J e) (P : Multiset I) :
    ∀ M : Multiset I, P.card = M.card → ∃ r : ℝ, 0 < r ∧
      bondMap N u v J ^ P.card - (r : ℂ) • labelMap i j (M.map point) (P.map point) ∈
        cone ((plane hij).generator (B := I)) := by
  induction P using Multiset.induction_on with
  | empty =>
    intro M h
    obtain rfl := Multiset.card_eq_zero.1 h.symm
    refine ⟨1, one_pos, ?_⟩
    convert (cone ((plane hij).generator (B := I))).zero_mem using 1
    ext σ
    simp [labelMap, labels]
  | cons x P ih =>
    intro M h
    obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.1
      (show 0 < M.card by rw [← h, Multiset.card_cons]; omega)
    obtain ⟨M, rfl⟩ := Multiset.exists_cons_of_mem hy
    obtain ⟨r, hr, hm⟩ := ih M (by simpa using h)
    obtain ⟨e, rfl, rfl, he⟩ := full x y
    refine ⟨J e * (1 / 2) * r, by positivity, ?_⟩
    have hl := label_mem (P := M.map point) (M := P.map point) hij
      (by simp only [Multiset.mem_map]; rintro _ ⟨x, _, rfl⟩; exact point_nonneg x)
      (by simp only [Multiset.mem_map]; rintro _ ⟨x, _, rfl⟩; exact point_nonneg x)
    convert (cone ((plane hij).generator (B := I))).add_mem
      ((cone _).mul_mem (bond_mem (plane hij) u v hJ) hm)
      ((cone _).mul_mem (bond_sub_mem (u := u) (v := v) hij hJ e) (smul_mem_cone hl hr.le)) using 1
    ext σ
    have hc : labelMap i j ((v e ::ₘ M).map point) ((u e ::ₘ P).map point) σ =
        value i j (point (v e)) σ * conj (value i j (point (u e)) σ) *
          labelMap i j (M.map point) (P.map point) σ := by
      rw [Multiset.map_cons, Multiset.map_cons]
      exact labels_cons _ _ _ _ σ
    simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.mul_apply,
      ContinuousMap.pow_apply, ContinuousMap.smul_apply, smul_eq_mul, hc, Multiset.card_cons,
      pow_succ, ContinuousMap.star_apply]
    rw [show valueMap i j (point (v e)) σ = value i j (point (v e)) σ from rfl,
      show valueMap i j (point (u e)) σ = value i j (point (u e)) σ from rfl]
    push_cast
    simp only [starRingEnd_apply]
    ring

/-- Every balanced table of sites is strictly positive. -/
theorem siteTable_pos (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e)
    (full : ∀ x y, ∃ e, u e = x ∧ v e = y ∧ 0 < J e) {P M : Multiset I} (h : P.card = M.card) :
    0 < siteTable u v J i j P M := by
  have : (prior I N).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure fun _ : I => sphereLaw N
  have hH := continuous_exchange (u := u) (v := v) (J := J) N
  obtain ⟨r, hr, hm⟩ := pow_sub_label_mem hij hJ full P M h
  have hB := bond_mem (plane hij) u v hJ
  set c : ℝ := ((P.card.factorial : ℝ))⁻¹ * r with hc
  have hc0 : 0 < c := by positivity
  have hd : NormedSpace.exp (bondMap N u v J) -
      (c : ℂ) • labelMap i j (M.map point) (P.map point) ∈
        cone ((plane hij).generator (B := I)) := by
    convert (cone _).add_mem (exp_sub_term_mem hB P.card)
      (smul_mem_cone hm (r := ((P.card.factorial : ℝ))⁻¹) (by positivity)) using 1
    ext σ
    simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      smul_eq_mul, hc]
    push_cast
    ring
  have hl := label_mem (P := P.map point) (M := M.map point) hij
    (by simp only [Multiset.mem_map]; rintro _ ⟨x, _, rfl⟩; exact point_nonneg x)
    (by simp only [Multiset.mem_map]; rintro _ ⟨x, _, rfl⟩; exact point_nonneg x)
  have hi := (plane hij).integral_mem_nonneg ((cone _).mul_mem hl hd)
  let L := labels i j (P.map point) (M.map point)
  have hL : Continuous L := continuous_labels i j _ _
  have hs (σ : I → Spin N) : labels i j (M.map point) (P.map point) σ = conj (L σ) := by
    simp only [L, labels, map_mul, map_multiset_prod, Multiset.map_map, Function.comp_def,
      Complex.conj_conj]
    exact mul_comm _ _
  have int {F : (I → Spin N) → ℝ} (hF : Continuous F) : Integrable F (prior I N) :=
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  have key : (∫ σ, (labelMap i j (P.map point) (M.map point) *
      (NormedSpace.exp (bondMap N u v J) -
        (c : ℂ) • labelMap i j (M.map point) (P.map point))) σ ∂prior I N).re =
      (∫ σ, (L σ).re * Real.exp (exchange u v J σ) ∂prior I N) -
        c * ∫ σ, Complex.normSq (L σ) ∂prior I N := by
    have i1 : Integrable (fun σ => (L σ).re * Real.exp (exchange u v J σ)) (prior I N) :=
      int ((Complex.continuous_re.comp hL).mul hH.rexp)
    have i2 : Integrable (fun σ => c * Complex.normSq (L σ)) (prior I N) :=
      int ((Complex.continuous_normSq.comp hL).const_mul c)
    rw [← integral_const_mul, ← integral_sub i1 i2]
    have hg := integral_re ((ContinuousMap.continuous (labelMap i j (P.map point) (M.map point) *
      (NormedSpace.exp (bondMap N u v J) -
        (c : ℂ) • labelMap i j (M.map point) (P.map point)))).integrable_of_hasCompactSupport
          (μ := prior I N) (.of_compactSpace _))
    simp only [RCLike.re_to_complex] at hg
    rw [← hg]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    change (L σ * (NormedSpace.exp (bondMap N u v J) σ -
      c * labels i j (M.map point) (P.map point) σ)).re = _
    rw [exp_apply, hs, show bondMap N u v J σ = ((exchange u v J σ : ℝ) : ℂ) from rfl,
      ← Complex.ofReal_exp, mul_sub, mul_left_comm (L σ), Complex.mul_conj, Complex.sub_re,
      Complex.re_mul_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [key] at hi
  have hp : 0 < ∫ σ, Complex.normSq (L σ) ∂prior I N := by
    let s : Spin N := ⟨EuclideanSpace.single i 1, by simp⟩
    have hs1 : coord i j s = 1 := by simp [coord, s, hij.symm]
    refine (Complex.continuous_normSq.comp hL).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (.of_compactSpace _) (fun σ => Complex.normSq_nonneg _) (x := fun _ => s) ?_
    have : L (fun _ => s) = 1 := by
      simp [L, labels, Multiset.map_map, value_point, hs1]
    simp [this]
  refine div_pos ?_ (LeeYang.partition_pos hH)
  exact (mul_pos hc0 hp).trans_le (sub_nonneg.1 hi)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Swap
end
