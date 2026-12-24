module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Frequency

/-! The curvature of a table on the time bonds of the periodic prism. The
wave of the interface sits at the corner of the transverse square, so its
curvature bounds that of every slowly varying table,
center/frequency.md, lines 80–97. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

open MeasureTheory PhaseDiagram

variable {N : ℕ+} {β : ℝ} {i j : Fin N}

section Torus

variable {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T}

/-- A table on the time bonds. -/
def timeTable (α : T → ℝ) (e : T × Fin 3) : ℝ := if e.2 = 0 then α e.1 else 0

theorem mean_action (F : (T → Spin N) → ℝ) :
    LeeYang.mean (action β p) F = ∫ η, F η ∂(torusLaw N β p).toMeasure :=
  (integral_torusLaw β p F).symm

def contactMean (β : ℝ) (p : Site →+ T) (i j : Fin N) : ℝ :=
  ∫ η, contact i j (η 0) (η (step p 0)) ∂(torusLaw N β p).toMeasure

omit [AddCommGroup T] [Fintype T] in
theorem continuous_contact (i j : Fin N) (x y : T) :
    Continuous fun η : T → Spin N => contact i j (η x) (η y) := by
  have h (k : Fin N) (z : T) : Continuous fun η : T → Spin N => (η z).val k :=
    (EuclideanSpace.proj k).continuous.comp (continuous_subtypeVal.comp (continuous_apply z))
  exact ((h i x).mul (h i y)).add ((h j x).mul (h j y))

theorem contact_le_one (h : i ≠ j) (s t : Spin N) : contact i j s t ≤ 1 := by
  have hs (s : Spin N) : s.val i^2 + s.val j^2 ≤ 1 := by
    have he : ‖s.val‖^2 = 1 := by rw [norm_eq_of_mem_sphere,one_pow]
    rw [EuclideanSpace.norm_sq_eq] at he
    simp only [Real.norm_eq_abs,sq_abs] at he
    have hp : s.val i^2 + s.val j^2 = ∑ k ∈ {i,j}, s.val k^2 :=
      (Finset.sum_pair (f := fun k => (s.val k^2 : ℝ)) h).symm
    exact (hp.trans_le (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => sq_nonneg _)).trans_eq he
  unfold contact
  nlinarith [hs s,hs t,sq_nonneg (s.val i - t.val i),sq_nonneg (s.val j - t.val j)]

theorem contactMean_le (h : i ≠ j) : contactMean β p i j ≤ 1 := by
  have hi : Integrable (fun η : T → Spin N => contact i j (η 0) (η (step p 0)))
      (torusLaw N β p).toMeasure :=
    (continuous_contact i j 0 (step p 0)).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integral_mono hi (integrable_const 1) fun η => contact_le_one h _ _).trans_eq ?_
  simp

theorem mean_contact (x : T) :
    ∫ η, contact i j (η x) (η (x + step p 0)) ∂(torusLaw N β p).toMeasure =
      contactMean β p i j := by
  have h := (stationary_torusLaw N β p).integral_shift x (continuous_contact i j 0 (step p 0))
  refine Eq.trans ?_ h
  simp only [torusShift,add_zero]

theorem curvature_time (α : T → ℝ) :
    torusCurvature β p i j (timeTable α) = β * contactMean β p i j * ∑ x, α x^2 -
      β^2 * ∑ x, ∑ y, α x * α y * corr β p i j (y-x) := by
  have hsum (f : T × Fin 3 → ℝ) (hf : ∀ x k, k ≠ 0 → f (x,k) = 0) :
      ∑ e, f e = ∑ x, f (x,0) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ =>
      Finset.sum_eq_single 0 (fun k _ hk => hf x k hk) fun h => (h (Finset.mem_univ _)).elim
  have hc (η : T → Spin N) : cost Prod.fst (target p) (fun _ => β) i j (timeTable α) η =
      ∑ x, (β * α x^2) * contact i j (η x) (η (x + step p 0)) := by
    rw [cost,hsum _ fun x k hk => by simp [timeTable,hk]]
    exact Finset.sum_congr rfl fun x _ => by simp [timeTable,target,step]
  have hf (η : T → Spin N) : flow Prod.fst (target p) (fun _ => β) i j (timeTable α) η =
      ∑ x, (β * α x) * current p i j x η := by
    rw [flow,hsum _ fun x k hk => by simp [timeTable,hk]]
    exact Finset.sum_congr rfl fun x _ => by simp [timeTable,target,step,current]
  have h1 : ∫ η, ∑ x, (β * α x^2) * contact i j (η x) (η (x + step p 0))
      ∂(torusLaw N β p).toMeasure = β * contactMean β p i j * ∑ x, α x^2 := by
    have hi (x : T) : Integrable (fun η : T → Spin N =>
        (β * α x^2) * contact i j (η x) (η (x + step p 0))) (torusLaw N β p).toMeasure :=
      (continuous_const.mul (continuous_contact i j x _)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [integral_finsetSum _ fun x _ => hi x,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_const_mul,mean_contact]
    ring
  have h2 : ∫ η, (∑ x, (β * α x) * current p i j x η)^2 ∂(torusLaw N β p).toMeasure =
      β^2 * ∑ x, ∑ y, α x * α y * corr β p i j (y-x) := by
    have hi (x y : T) : Integrable (fun η : T → Spin N => (β^2 * (α x * α y)) *
        (current p i j x η * current p i j y η)) (torusLaw N β p).toMeasure :=
      (continuous_const.mul ((continuous_current p i j x).mul
        (continuous_current p i j y))).integrable_of_hasCompactSupport (.of_compactSpace _)
    have he (η : T → Spin N) : (∑ x, (β * α x) * current p i j x η)^2 =
        ∑ x, ∑ y, (β^2 * (α x * α y)) * (current p i j x η * current p i j y η) := by
      rw [sq,Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    simp only [he]
    rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun y _ => hi x y,Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_const_mul,integral_current,mul_assoc]
  rw [torusCurvature,curvature,mean_action,mean_action]
  simp only [hc,hf]
  rw [h1,h2]

end Torus

section Wave

theorem sum_cosine_shift {L : ℕ} [NeZero L] {κ : ZMod L} (hκ : 2 * κ ≠ 0) (d : ZMod L) :
    ∑ x, cosine κ x * cosine κ (x+d) = L / 2 * cosine κ d := by
  have hz : ∑ x, wind (2*κ) x = 0 := by
    have h := sum_wind (L := L) (2*κ)
    simp only [wind_comm _ (2*κ)] at h
    rw [h,ite_eq_right hκ]
  have hp (x : ZMod L) : cosine κ x * cosine κ (x+d) =
      (wind κ d * wind (2*κ) x).re / 2 + cosine κ d / 2 := by
    have h1 : wind κ d * wind (2*κ) x = wind κ x * wind κ (x+d) := by
      have : wind (2*κ) x = wind κ x * wind κ x := by
        rw [← wind_add,wind_comm,wind_comm κ,← two_mul x,wind,wind]
        congr 1
        ring
      rw [this,wind_add]
      ring
    have h2 : cosine κ d = cosine κ ((x+d) - x) := by rw [add_sub_cancel_left]
    rw [h1,h2,cosine_sub,Complex.mul_re]
    unfold cosine sine
    ring
  simp only [hp]
  rw [Finset.sum_add_distrib,← Finset.sum_div,← Complex.re_sum,← Finset.mul_sum,hz,mul_zero,
    Complex.zero_re,zero_div,zero_add,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
  ring

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The wave at the two equal transverse frequencies. -/
def corner (κ : ZMod M) (x : Prism n M) : ℝ := 2 * cosine κ x.2.1 * cosine κ x.2.2

theorem sum_corner {κ : ZMod M} (hκ : 2 * κ ≠ 0) (d : Prism n M) :
    ∑ x, corner κ x * corner κ (x+d) =
      (n * M^2 : ℕ) * (cosine κ d.2.1 * cosine κ d.2.2) := by
  have h : ∑ x, corner κ x * corner κ (x+d) = ∑ _t : ZMod n,
      4 * ((∑ a, cosine κ a * cosine κ (a+d.2.1)) * ∑ b, cosine κ b * cosine κ (b+d.2.2)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Fintype.sum_prod_type,Finset.sum_mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [corner,Prod.fst_add,Prod.snd_add]
    ring
  rw [h,sum_cosine_shift hκ,sum_cosine_shift hκ,Finset.sum_const,Finset.card_univ,ZMod.card,
    nsmul_eq_mul]
  push_cast
  ring

theorem corner_square {κ : ZMod M} (hκ : 2 * κ ≠ 0) :
    ∑ x : Prism n M, corner κ x^2 = (n * M^2 : ℕ) := by
  have h := sum_corner (n := n) hκ 0
  simp only [add_zero,Prod.snd_zero,Prod.fst_zero] at h
  have h0 : cosine κ 0 = 1 := by rw [cosine,wind_comm,wind_zero,Complex.one_re]
  rw [h0,mul_one,mul_one] at h
  rw [← h]
  exact Finset.sum_congr rfl fun x _ => sq _

theorem curvature_corner {κ : ZMod M} (hκ : 2 * κ ≠ 0) :
    torusCurvature β (prismMap n M) i j (timeTable (corner κ)) =
      (n * M^2 : ℕ) * (β * contactMean β (prismMap n M) i j -
        β^2 * symbol β i j n M 0 κ κ) := by
  have hs : ∑ x, ∑ y, corner κ x * corner κ y * corr β (prismMap n M) i j (y-x) =
      (n * M^2 : ℕ) * symbol β i j n M 0 κ κ := by
    have h (x : Prism n M) :
        ∑ y, corner κ x * corner κ y * corr β (prismMap n M) i j (y-x) =
          ∑ d, corner κ x * corner κ (x+d) * corr β (prismMap n M) i j d := by
      rw [← Equiv.sum_comp (Equiv.addLeft x) (fun y =>
        corner κ x * corner κ y * corr β (prismMap n M) i j (y-x))]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Equiv.coe_addLeft,add_sub_cancel_left]
    simp only [h]
    rw [Finset.sum_comm,symbol,Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_mul,sum_corner hκ,cosine_zero,one_mul]
    ring
  rw [curvature_time,corner_square hκ,hs]
  ring

end Wave

/-- The curvature of a time table is at most the stiffness times its square,
up to the transverse differences. -/
theorem curvature_le {r m q s : ℕ} (hβ : 0 ≤ β) (h : i ≠ j) (hq : 0 < q)
    (hs : 2 * q * s = len m) {κ : ZMod (len m)} (hk : height κ = s) (hm : s ≤ m)
    (hκ : 2 * κ ≠ 0)
    (hn : 0 ≤ torusCurvature β (prismMap (len r) (len m)) i j (timeTable (corner κ)))
    (α : Prism (len r) (len m) → ℝ) :
    torusCurvature β (prismMap (len r) (len m)) i j (timeTable α) ≤
      torusCurvature β (prismMap (len r) (len m)) i j (timeTable (corner κ)) /
        (len r * (len m)^2 : ℕ) * ∑ x, α x^2 + β * (roughness q α / q) := by
  have hc : (0:ℝ) < (len r * (len m)^2 : ℕ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (len_pos r) (pow_pos (len_pos m) 2))
  have hf := form_ge (β := β) (i := i) (j := j) (r := r) hβ hq hs hk hm α
  rw [curvature_corner hκ] at hn ⊢
  have hn' := nonneg_of_mul_nonneg_right hn hc
  rw [mul_div_cancel_left₀ _ hc.ne',curvature_time]
  have hr : 0 ≤ roughness q α / q := div_nonneg (Finset.sum_nonneg fun _ _ =>
    add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (Nat.cast_nonneg q)
  have h1 := mul_le_mul_of_nonneg_left hf (sq_nonneg β)
  have h2 : β^2 * symbol β i j (len r) (len m) 0 κ κ ≤ β := by
    have h3 := mul_le_mul_of_nonneg_left
      (contactMean_le (β := β) (p := prismMap (len r) (len m)) h) hβ
    linarith only [hn',h3]
  have h4 := mul_le_mul_of_nonneg_right h2 hr
  linarith only [h1,h4]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end
