module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary.Similarity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Pair

/-!
# Inversion of the mixed kernel

The inverse of a symmetric magnetic pair is one symmetric pair. Its
half-width is divided by the product of the two distances to the pole.
The change of the strength cancels the magnetic dimension of the two
ends and leaves the dimension two of a current. The new center and
direction converge to the inverted center and the reflected direction.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open Multiple
open Function Filter
open scoped Topology
open scoped Matrix
open Stress.Inversion (product center orient width product_pos product_zero continuous_product
  eventually_ne endpoint_plus endpoint_minus orient_unit)
open Stress.Geometry (radius_pos secant secant_zero reflection_orthogonal)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S₀ : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {C S : Type} [Fintype C] [Fintype S] [DecidableEq C] {n : ℕ}
    {ι : Type} [Fintype ι] {y u : Point 2}

open ScalarCurrentKernel (transform dimension)

theorem center_tendsto (hy : y ≠ 0) (u : Point 2) :
    Tendsto (center y u) (𝓝 0) (𝓝 (inversion y)) := by
  have hr := (radius_pos hy).ne'
  have hp : product y u 0 ^ 2 ≠ 0 := by rw [product_zero]; positivity
  have hc : ContinuousAt (center y u) 0 := by
    unfold center
    have hd : Continuous fun h : ℝ => (radius y ^ 2 + h ^ 2) • y - (2 * h ^ 2 * (y ⬝ᵥ u)) • u := by
      fun_prop
    exact (((continuous_product y u).pow 2).continuousAt.inv₀ hp).smul hd.continuousAt
  have he : center y u 0 = inversion y := by
    funext i
    simp only [center, product_zero, inversion, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring
  rw [← he]
  exact hc

theorem orient_tendsto (hy : y ≠ 0) (u : Point 2) :
    Tendsto (orient y u) (𝓝 0) (𝓝 ((reflection y).mulVec u)) := by
  have hr := (radius_pos hy).ne'
  have hp : product y u 0 ≠ 0 := by rw [product_zero]; positivity
  have hc : ContinuousAt (orient y u) 0 := by
    unfold orient secant
    have hd : Continuous fun h : ℝ => (radius y ^ 2 + h ^ 2) • u - (2 * (y ⬝ᵥ u)) • y := by
      fun_prop
    exact ((continuous_product y u).continuousAt.inv₀ hp).smul hd.continuousAt
  have he : orient y u 0 = (reflection y).mulVec u := by
    rw [orient, product_zero, secant_zero hy, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hr),
      one_smul]
    rfl
  rw [← he]
  exact hc

theorem width_tendsto (hy : y ≠ 0) (u : Point 2) :
    Tendsto (width y u) (𝓝[>] 0) (𝓝[>] 0) := by
  have hr := radius_pos hy
  have hp : Tendsto (product y u) (𝓝[>] 0) (𝓝 (radius y ^ 2)) := by
    rw [← product_zero y u]
    exact ((continuous_product y u).tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h := (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))).div hp
      (pow_ne_zero 2 hr.ne')
    rw [zero_div] at h
    exact h
  · filter_upwards [self_mem_nhdsWithin, eventually_ne hy u] with t ht hn
    exact div_pos ht (product_pos hn.1 hn.2)

theorem word_inversion (hk : Conformal K Δ) (l : ι → Fin 2) {x : ι → Point 2} (hx : Injective x)
    (h₀ : ∀ i, x i ≠ 0) : word K l (fun i => inversion (x i)) =
      (∏ i, radius (x i) ^ (2 * Δ)) * word K l x := by
  have h := (hk _ (l ∘ (Fintype.equivFin ι).symm) (x ∘ (Fintype.equivFin ι).symm)
    (hx.comp (Equiv.injective _))).2 fun i => h₀ _
  have hp : ∏ i, radius (x i) ^ (2 * Δ) =
      ∏ i, radius ((x ∘ (Fintype.equivFin ι).symm) i) ^ (2 * Δ) :=
    ((Fintype.equivFin ι).symm.prod_comp fun i => radius (x i) ^ (2 * Δ)).symm
  rw [hp]
  exact h

/-- Centers of the inverted pairs and inverted positions of the spins. -/
def invertedPoint (v : C → Point 2) (w : C → ℝ) (x : C ⊕ S → Point 2) : C ⊕ S → Point 2 :=
  Sum.elim (fun c => center (x (.inl c)) (v c) (w c)) fun s => inversion (x (.inr s))

omit [Fintype C] [Fintype S] [DecidableEq C] in
theorem ends_inverted {v : C → Point 2} (hv : ∀ c, radius (v c) = 1) {w : C → ℝ}
    {x : C ⊕ S → Point 2}
    (hn : ∀ c, x (.inl c) + w c • v c ≠ 0 ∧ x (.inl c) - w c • v c ≠ 0) :
    ends (fun c => orient (x (.inl c)) (v c) (w c)) (fun c => width (x (.inl c)) (v c) (w c))
      (invertedPoint v w x) = fun k => inversion (ends v w x k) := by
  funext k
  rcases k with ⟨c, b⟩ | s
  · cases b
    · simp only [ends, invertedPoint, sign, Sum.elim_inl, Bool.false_eq_true, ite_false,
        neg_one_mul, neg_smul, ← sub_eq_add_neg]
      exact (endpoint_minus (hv c) (hn c).1 (hn c).2).symm
    · simp only [ends, invertedPoint, sign, Sum.elim_inl, ite_true, one_mul]
      exact (endpoint_plus (hv c) (hn c).1 (hn c).2).symm
  · rfl

theorem packed_inversion (hk : Conformal K Δ) (B : ℝ) {v : C → Point 2}
    (hv : ∀ c, radius (v c) = 1) {w : C → ℝ} (hw : ∀ c, 0 < w c) (l : S → Fin 2)
    {x : C ⊕ S → Point 2} (hx : Injective (ends v w x)) (h₀ : ∀ s, x (.inr s) ≠ 0)
    (hn : ∀ c, x (.inl c) + w c • v c ≠ 0 ∧ x (.inl c) - w c • v c ≠ 0) :
    packed K Δ B (fun c => orient (x (.inl c)) (v c) (w c))
        (fun c => width (x (.inl c)) (v c) (w c)) l (invertedPoint v w x) =
      ((∏ c, product (x (.inl c)) (v c) (w c) ^ 2) * ∏ s, radius (x (.inr s)) ^ (2 * Δ)) *
        packed K Δ B v w l x := by
  let P (c : C) := product (x (.inl c)) (v c) (w c)
  have hP (c : C) : 0 < P c := product_pos (hn c).1 (hn c).2
  have hne : ∀ k, ends v w x k ≠ 0 := by
    rintro (⟨c, b⟩ | s)
    · cases b
      · simpa only [ends, sign, Sum.elim_inl, Bool.false_eq_true, ite_false, neg_one_mul,
          neg_smul, ← sub_eq_add_neg] using (hn c).2
      · simpa only [ends, sign, Sum.elim_inl, ite_true, one_mul] using (hn c).1
    · exact h₀ s
  have hr : ∏ k, radius (ends v w x k) ^ (2 * Δ) =
      (∏ c, P c ^ (2 * Δ)) * ∏ s, radius (x (.inr s)) ^ (2 * Δ) := by
    rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
    congr 1
    refine Finset.prod_congr rfl fun c _ => ?_
    have hm (p q : Point 2) : radius p ^ (2 * Δ) * radius q ^ (2 * Δ) =
        (radius p * radius q) ^ (2 * Δ) :=
      (Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).symm
    rw [Fintype.prod_bool, hm]
    congr 1
    simp only [ends, sign, Sum.elim_inl, Bool.false_eq_true, ite_false, ite_true, neg_one_mul,
      one_mul, neg_smul, ← sub_eq_add_neg]
    rfl
  have hs (c : C) : strength Δ B (width (x (.inl c)) (v c) (w c)) =
      (P c)⁻¹ ^ (2 * Δ - 2) * strength Δ B (w c) := by
    rw [← strength_scale Δ B (inv_pos.mpr (hP c)) (hw c), width, div_eq_inv_mul]
  have hc : (∏ c, (P c)⁻¹ ^ (2 * Δ - 2)) * ∏ c, P c ^ (2 * Δ) = ∏ c, P c ^ 2 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [Real.inv_rpow (hP c).le, ← Real.rpow_neg (hP c).le, ← Real.rpow_add (hP c),
      ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  change _ = ((∏ c, P c ^ 2) * _) * _
  rw [← hc]
  simp only [packed, ends_inverted hv hn, hs, Finset.prod_mul_distrib,
    word_inversion hk _ hx hne, hr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

omit [Fintype ι] in
theorem inversion_injective {x : ι → Point 2} (hx : Injective x) (h₀ : ∀ i, x i ≠ 0) :
    Injective fun i => inversion (x i) := by
  intro i j hij
  have hi {y : Point 2} (hy : y ≠ 0) : inversion (inversion y) = y := by
    have hr := (radius_pos hy).ne'
    have hq : radius (inversion y) = (radius y)⁻¹ := by
      rw [inversion, Stress.Geometry.radius_smul (by positivity)]
      field_simp
    rw [inversion, hq, inversion, smul_smul]
    have he : ((radius y)⁻¹ ^ 2)⁻¹ * (radius y ^ 2)⁻¹ = 1 := by field_simp
    rw [he, one_smul]
  exact hx (by rw [← hi (h₀ i), ← hi (h₀ j)]; exact congrArg inversion hij)

theorem value_inversion (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ)
    (l : S → Fin 2) {v : C → Point 2} (hv : ∀ c, radius (v c) = 1) {x : C ⊕ S → Point 2}
    (hx : Injective x) (h₀ : ∀ k, x k ≠ 0) :
    value K Δ B l (fun c => (reflection (x (.inl c))).mulVec (v c)) (fun k => inversion (x k)) =
      ((∏ c, (radius (x (.inl c)) ^ 2) ^ 2) * ∏ s, radius (x (.inr s)) ^ (2 * Δ)) *
        value K Δ B l v x := by
  have := small_neBot (C := C)
  have hw (c : C) := small_component (C := C) c
  have hw₀ (c : C) := (hw c).mono_right nhdsWithin_le_nhds
  have hn : ∀ᶠ w in small C, ∀ c, x (.inl c) + w c • v c ≠ 0 ∧ x (.inl c) - w c • v c ≠ 0 :=
    eventually_all.mpr fun c => (hw c).eventually (eventually_ne (h₀ _) (v c))
  have hpos : ∀ᶠ w in small C, ∀ c, 0 < w c :=
    eventually_all.mpr fun c => (hw c).eventually self_mem_nhdsWithin
  have h₁ := packed_moving hν hS h ht B l (F := small C)
    (v := fun w c => orient (x (.inl c)) (v c) (w c))
    (v₀ := fun c => (reflection (x (.inl c))).mulVec (v c))
    (w := fun w c => width (x (.inl c)) (v c) (w c)) (x := fun w => invertedPoint v w x)
    (x₀ := fun k => inversion (x k))
    (by filter_upwards [hn, hpos] with w hw hw' c
        exact orient_unit (hv c) (hw' c) (hw c).1 (hw c).2)
    (fun c => (Stress.Geometry.radius_mulVec (reflection_orthogonal (h₀ _)) _).trans (hv c))
    (tendsto_pi_nhds.mpr fun c => (orient_tendsto (h₀ _) (v c)).comp (hw₀ c))
    (tendsto_small fun c => (width_tendsto (h₀ _) (v c)).comp (hw c))
    (tendsto_pi_nhds.mpr fun k => by
      rcases k with c | s
      · exact (center_tendsto (h₀ _) (v c)).comp (hw₀ c)
      · exact tendsto_const_nhds)
    (inversion_injective hx h₀)
  have hf : Tendsto (fun w : C → ℝ => (∏ c, product (x (.inl c)) (v c) (w c) ^ 2) *
      ∏ s, radius (x (.inr s)) ^ (2 * Δ)) (small C)
      (𝓝 ((∏ c, (radius (x (.inl c)) ^ 2) ^ 2) * ∏ s, radius (x (.inr s)) ^ (2 * Δ))) := by
    refine Tendsto.mul_const _ (tendsto_finsetProd _ fun c _ => ?_)
    have hc := ((continuous_product (x (.inl c)) (v c)).tendsto 0).comp (hw₀ c)
    rw [product_zero] at hc
    exact hc.pow 2
  refine tendsto_nhds_unique h₁ ((hf.mul (value_tendsto hν hS h ht B l hv hx)).congr' ?_)
  filter_upwards [ends_eventually hv hx, hpos, hn] with w hi hp hn
  exact (packed_inversion h.primary B hv hp l hi (fun s => h₀ _) hn).symm

theorem reflection_unit {y : Point 2} (hy : y ≠ 0) :
    (reflection y).transpose * reflection y = 1 := reflection_orthogonal hy

theorem kind_inversion (y : Point 2) (l : Label) :
    kind (radius y ^ (2 * Δ)) ((radius y ^ 2) ^ 2) l =
      radius y ^ (2 * dimension (fun _ => Δ) l) := by
  rcases l with v | u
  · simp only [kind, dimension]
  · simp only [kind, dimension]
    rw [← pow_mul, ← Real.rpow_natCast]
    norm_num

/-- Covariance under the inversion, with one reflection at each current. -/
theorem kernel_inversion (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ)
    (l : Fin n → Label) {x : Config 2 n} (hx : Injective x) (h₀ : ∀ i, x i ≠ 0) :
    kernel K Δ B n (fun i => transform (reflection (x i)) (l i)) (inversion ∘ x) =
      (∏ i, radius (x i) ^ (2 * dimension (fun _ => Δ) (l i))) * kernel K Δ B n l x := by
  let x' : Config 2 n := fun i => inversion (x i)
  have hv : ∀ (C S : Type) [Fintype C] [Fintype S] [DecidableEq C] (e : C ⊕ S ≃ Fin n)
      (v : C → Point 2) (t : S → Fin 2), (∀ c, radius (v c) = 1) →
        value K Δ B t (fun c => (reflection (x (e (.inl c)))).mulVec (v c)) (x' ∘ e) =
          ((∏ c, (radius (x (e (.inl c))) ^ 2) ^ 2) *
            ∏ s, radius (x (e (.inr s))) ^ (2 * Δ)) * value K Δ B t v (x ∘ e) := by
    intro C S _ _ _ e v t hv
    exact value_inversion (x := x ∘ e) hν hS h ht B t hv (hx.comp e.injective) fun k => h₀ (e k)
  have hk := kernel_transport hν hS h ht B hx (x' := x') (inversion_injective hx h₀)
    (fun i => reflection (x i)) (fun i => reflection_unit (h₀ i))
    (fun i => radius (x i) ^ (2 * Δ)) (fun i => (radius (x i) ^ 2) ^ 2) hv l
  simp only [kind_inversion] at hk
  exact hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary
end
