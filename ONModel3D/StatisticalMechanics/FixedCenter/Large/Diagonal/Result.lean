module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal.Bond

/-! The local lower bound for the charge deficit of a finite circle system,
uniform-phase-diagram/arm/diagonal.md, (1). The graph and the coefficients are
arbitrary. The constant depends only on the bounds near the independent set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal

open MeasureTheory PhaseDiagram Lift

variable {I E : Type} [Fintype I]

/-- Measure all angles from the angle at the site of the field. -/
def relative (I : Type) : (Option I → Circle) →* (I → Circle) where
  toFun z i := z (some i) / z none
  map_one' := funext fun _ => div_one 1
  map_mul' _ _ := funext fun _ => mul_div_mul_comm _ _ _ _

theorem relative_preserving :
    MeasurePreserving (relative I) (XY.product (Option I)) (XY.product I) := by
  refine MonoidHom.measurePreserving ?_ ?_ (by rw [measure_univ, measure_univ])
  · exact continuous_pi fun i => (continuous_apply (some i)).div' (continuous_apply none)
  · intro x
    refine ⟨fun o => o.elim 1 x, funext fun i => ?_⟩
    exact div_one (x i)

theorem integral_relative {F : (I → Circle) → ℝ} (hF : Continuous F) :
    ∫ z, F (relative I z) ∂XY.product (Option I) = ∫ x, F x ∂XY.product I := by
  have h := relative_preserving (I := I)
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hF.aestronglyMeasurable]

variable [Fintype E] [DecidableEq I] {u v : E → I} {A : E → ℝ} {g : I → ℝ}

/-- The contribution of the loops. -/
def loops (u v : E → I) (A : E → ℝ) : ℝ := ∑ e, if u e = v e then A e else 0

theorem energy_bond (z : Option I → Circle) :
    energy (bond u v A g) 1 z + loops u v A =
      (∑ e, A e * XY.re (relative I z (u e) / relative I z (v e))) +
        ∑ i, g i * XY.re (relative I z i) := by
  have h1 (i j : I) : relative I z i / relative I z j = z (some i) / z (some j) :=
    div_div_div_cancel_right _ _ _
  have h2 : ∑ i, ∑ j, strength u v A i j * XY.re (z (some i) / z (some j)) =
      2 * ∑ e, if u e = v e then 0 else A e * XY.re (z (some (u e)) / z (some (v e))) := by
    have h3 (i j : I) : strength u v A i j * XY.re (z (some i) / z (some j)) =
        ∑ e, if u e = v e then 0 else A e * XY.re (z (some (u e)) / z (some (v e))) *
          ((if u e = i ∧ v e = j then 1 else 0) + if u e = j ∧ v e = i then 1 else 0) := by
      rw [strength]
      split_ifs with hij
      · subst hij
        rw [zero_mul]
        refine (Finset.sum_eq_zero fun e _ => ?_).symm
        split_ifs with h4 h5
        · rfl
        · exact absurd (h5.1.trans h5.2.symm) h4
        · ring
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases h5 : u e = i ∧ v e = j
        · have h6 : u e ≠ v e := fun h => hij (h5.1.symm.trans (h.trans h5.2))
          have h7 : ¬(u e = j ∧ v e = i) := fun h => hij (h5.1.symm.trans h.1)
          rw [ite_eq_right h6, ite_eq_left h5, ite_eq_right h7, h5.1, h5.2]
          ring
        · by_cases h7 : u e = j ∧ v e = i
          · have h6 : u e ≠ v e := fun h => hij (h7.2.symm.trans (h.symm.trans h7.1))
            rw [ite_eq_right h6, ite_eq_right h5, ite_eq_left h7, h7.1, h7.2, re_ratio_comm]
            ring
          · rw [ite_eq_right h5, ite_eq_right h7]
            simp
    simp only [h3]
    have h4 : ∀ i, ∑ j, ∑ e, (if u e = v e then 0 else
        A e * XY.re (z (some (u e)) / z (some (v e))) *
          ((if u e = i ∧ v e = j then 1 else 0) + if u e = j ∧ v e = i then 1 else 0)) =
        ∑ e, (if u e = v e then 0 else A e * XY.re (z (some (u e)) / z (some (v e)))) *
          ((if u e = i then 1 else 0) + if v e = i then 1 else 0) := by
      intro i
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h5 : u e = v e
      · simp only [ite_eq_left h5, Finset.sum_const_zero, zero_mul]
      · simp only [ite_eq_right h5]
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        congr 2
        · by_cases h : u e = i <;> simp [h]
        · by_cases h : v e = i <;> simp [h]
    simp only [h4]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
    ring
  have h5 : (∑ e, if u e = v e then 0 else A e * XY.re (z (some (u e)) / z (some (v e)))) +
      loops u v A = ∑ e, A e * XY.re (z (some (u e)) / z (some (v e))) := by
    rw [loops, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs with h
    · rw [h, div_self', zero_add]
      simp [XY.re]
    · rw [add_zero]
  simp only [h1]
  rw [energy]
  simp only [Fintype.sum_option, bond, Pi.one_apply, mul_one, zero_mul, zero_add,
    Finset.sum_add_distrib, h2]
  have h6 : ∑ i, g i * XY.re (z none / z (some i)) = ∑ i, g i * XY.re (z (some i) / z none) :=
    Finset.sum_congr rfl fun i _ => by rw [re_ratio_comm]
  rw [h6, ← h5]
  change _ = _ + ∑ i, g i * XY.re (z (some i) / z none)
  ring

/-- A neutral integral in terms of the angles measured from the site of the field. -/
theorem value_relative (r : Option I → ℤ) {F : (I → Circle) → ℝ} (hF : Continuous F)
    (h : ∀ z, XY.re (phase r z) = F (relative I z)) :
    value (bond u v A g) r 1 * Real.exp (loops u v A) =
      ∫ x, F x * XY.angleWeight (Plane.charge u v) (Sum.elim A g) 1 x ∂XY.product I := by
  have hc : Continuous fun x => F x * XY.angleWeight (Plane.charge u v) (Sum.elim A g) 1 x :=
    hF.mul (XY.continuous_angleWeight _ _ _)
  rw [← integral_relative hc, value, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [h, mul_assoc, ← Real.exp_add, energy_bond, XY.angleWeight, Fintype.sum_sum_type]
  simp

/-- The means of the circle system as quotients of neutral integrals. -/
theorem value_eq_mean (r : Option I → ℤ) {F : (I → Circle) → ℝ} (hF : Continuous F)
    (h : ∀ z, XY.re (phase r z) = F (relative I z)) :
    value (bond u v A g) r 1 = value (bond u v A g) 0 1 * circleMean u v A g F := by
  have h1 := value_relative (u := u) (v := v) (A := A) (g := g) r hF h
  have h2 := value_relative (u := u) (v := v) (A := A) (g := g) 0 (F := fun _ => 1)
    continuous_const fun z => by
      rw [phase_zero]
      simp [XY.re]
  have he := Real.exp_pos (loops u v A)
  have h3 : ∫ x, 1 * XY.angleWeight (Plane.charge u v) (Sum.elim A g) 1 x ∂XY.product I =
      XY.partition (Plane.charge u v) (Sum.elim A g) 1 := by
    simp only [one_mul]
    rfl
  have hz := XY.partition_pos (Plane.charge u v) (Sum.elim A g) (1 : E ⊕ I → Circle)
  rw [h3] at h2
  apply mul_right_cancel₀ he.ne'
  rw [h1, mul_right_comm, h2, circleMean, XY.angleAverage, mul_div_cancel₀ _ hz.ne']

theorem value_first (i : I) : value (bond u v A g) (hop (some i) none) 1 =
    value (bond u v A g) 0 1 * circleMean u v A g fun x => XY.re (x i) := by
  rw [← value_neg, hop_neg]
  exact value_eq_mean _ (XY.continuous_re.comp (continuous_apply i)) fun z => by
    rw [phase_hop]
    rfl

theorem value_second (i j : I) :
    value (bond u v A g) (hop (some i) none + hop (some j) none) 1 =
      value (bond u v A g) 0 1 * circleMean u v A g fun x => XY.re (x i * x j) := by
  rw [← value_neg, neg_add, hop_neg, hop_neg]
  exact value_eq_mean _ (XY.continuous_re.comp ((continuous_apply i).mul (continuous_apply j)))
    fun z => by
      rw [phase_add]
      change XY.re (phase (hop none (some i)) z * phase (hop none (some j)) z) = _
      rw [phase_hop, phase_hop]
      rfl

/-- The quadratic form in terms of means. -/
theorem square_eq (w : I → ℝ) : square (bond u v A g) none (fun x => x.elim 0 w) none 0 1 =
    value (bond u v A g) 0 1 ^ 2 * ((∑ i, w i * circleMean u v A g fun z => XY.re (z i)) ^ 2 -
      ∑ i, ∑ j, w i * w j * circleMean u v A g fun z => XY.re (z i * z j)) := by
  have h1 (F : Option I → Option I → ℝ) :
      ∑ p ∈ Finset.univ.erase none ×ˢ Finset.univ.erase none, F p.1 p.2 =
        ∑ i : I, ∑ j : I, F (some i) (some j) := by
    have h2 (G : Option I → ℝ) : ∑ x ∈ Finset.univ.erase none, G x = ∑ i : I, G (some i) := by
      rw [← add_right_inj (G none), Finset.add_sum_erase _ _ (Finset.mem_univ _),
        Fintype.sum_option]
    rw [Finset.sum_product, h2]
    exact Finset.sum_congr rfl fun i _ => h2 _
  rw [square, h1 fun x y => x.elim 0 w * y.elim 0 w * mixed (bond u v A g) none x y none 0 1,
    sq (∑ i, w i * _), Finset.sum_mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h3 : mixed (bond u v A g) none (some i) (some j) none 0 1 =
      value (bond u v A g) (hop (some i) none) 1 * value (bond u v A g) (hop (some j) none) 1 -
        value (bond u v A g) 0 1 *
          value (bond u v A g) (hop (some i) none + hop (some j) none) 1 := by
    simp only [mixed, flow, cross, ite_true, hop_self, add_zero, zero_add, Pi.one_apply]
    ring
  rw [h3, value_first, value_first, value_second]
  change w i * w j * _ = _
  ring

/-- The local lower bound for the circle system. -/
theorem circle_bound : CircleBound := by
  classical
  intro d k K hk
  let K₀ := max K 0
  have hK₀ : 0 ≤ K₀ := le_max_right _ _
  let T := K₀ + 2 * (d * K₀)
  have hT : 0 ≤ T := by positivity
  refine ⟨floor d k T T, floor_pos hk hT, ?_⟩
  intro I E _ _ u v A g S hl w
  have hl' : Local u v A g S d k K₀ :=
    { hl with
      upper := fun i hi j hj e he => (hl.upper i hi j hj e he).trans (le_max_left _ _)
      field := fun i hi j hj => (hl.field i hi j hj).trans (le_max_left _ _) }
  have hB := coupling_bond (u := u) (v := v) hl.coupling_nonneg hl.field_nonneg
  have h1 := square_lower hB (sparse_bond hl' hK₀) (by simp) hT hk hT (bond_lower hl')
    (bond_sum hl' hK₀) (fun x => x.elim 0 w)
  rw [square_eq, Finset.sum_image fun i _ j _ h => Option.some_injective _ h] at h1
  have hz := value_zero_pos (bond u v A g) 1
  have h2 (i : I) : value (bond u v A g) (twice none (some i)) 1 = value (bond u v A g) 0 1 *
      circleMean u v A g fun x => XY.re (x i * x i) := by
    rw [← value_second, ← value_neg]
    congr 1
    unfold twice hop one
    abel
  simp only [h2] at h1
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) h1) (pow_pos hz 2)
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = floor d k T T * (w i ^ 2 * _)
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal
end
