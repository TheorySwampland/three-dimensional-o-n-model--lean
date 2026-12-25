module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Colour.Plane
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Colour.Input

/-! All moments of a window of labels of any colours are bounded. The monomials are parts of the
labels of coordinate planes, and all planes have the same law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)
open QuantumFieldTheory.SpinField (Critical.rotate Critical.IsSpinSymmetric)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {R' : ℕ}

/-- Two pairs of different colours are related by a permutation. -/
theorem exists_permutation {a b i j : Fin N} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ π : Equiv.Perm (Fin N), π a = i ∧ π b = j := by
  let c := Equiv.swap a i b
  have hc : c ≠ i := fun h => hab (by
    have h1 : Equiv.swap a i b = Equiv.swap a i a := by rw [Equiv.swap_apply_left]; exact h
    exact ((Equiv.swap a i).injective h1).symm)
  refine ⟨(Equiv.swap a i).trans (Equiv.swap c j),?_,?_⟩
  · rw [Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hc.symm hij]
  · rw [Equiv.trans_apply]
    exact Equiv.swap_apply_left c j

theorem continuous_planar (a b : Fin N) (d : Bool) (w : Site →₀ ℝ) :
    Continuous (planar a b d w : SpinConfiguration N → ℂ) := by
  refine continuous_finsetSum _ fun x _ => continuous_const.mul ?_
  have hc : Continuous fun σ : SpinConfiguration N => coord a b (σ x) :=
    (continuous_coord a b).comp (continuous_apply x)
  split_ifs
  · exact hc.pow 2
  · exact hc

/-- All planes have the same moments. -/
theorem plane_change (h : Threshold.BoundaryState β ν) {a b i j : Fin N} (hab : a ≠ b) (hij : i ≠ j)
    (d : Bool) (w : Site →₀ ℝ) (U : ℂ) (n : ℕ) :
    ∫ σ, ‖planar a b d w σ / U‖ ^ n ∂ν.toMeasure = ∫ σ, ‖planar i j d w σ / U‖ ^ n ∂ν.toMeasure := by
  obtain ⟨π,h1,h2⟩ := exists_permutation hab hij
  let V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π.symm
  have h3 := (Growth.reflected h).2.1.integral_rotate V
    (g := fun σ => ‖planar a b d w σ / U‖ ^ n) (((continuous_planar a b d w).div_const U).norm.pow n)
  rw [← h3]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have h4 : planar a b d w (Critical.rotate V σ) = planar i j d w σ := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have h5 : coord a b (Critical.rotate V σ x) = coord i j (σ x) := by
      have e (k : Fin N) : (Critical.rotate V σ x).val k = (σ x).val (π k) := rfl
      change ((Critical.rotate V σ x).val a : ℂ) + Complex.I * ((Critical.rotate V σ x).val b : ℂ) =
        ((σ x).val i : ℂ) + Complex.I * ((σ x).val j : ℂ)
      rw [e,e,h1,h2]
    simp only [h5]
  simp only [h4]

theorem pow_sum_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {t : ι → ℝ} (ht : ∀ k ∈ s, 0 ≤ t k)
    (n : ℕ) : (∑ k ∈ s, t k) ^ n ≤ (s.card : ℝ) ^ n * ∑ k ∈ s, t k ^ n := by
  obtain ⟨m,hm,hmax⟩ := s.exists_max_image t hs
  have h1 : ∑ k ∈ s, t k ≤ s.card * t m := by
    have := Finset.sum_le_card_nsmul s t (t m) hmax
    rwa [nsmul_eq_mul] at this
  calc _ ≤ (s.card * t m) ^ n := pow_le_pow_left₀ (Finset.sum_nonneg ht) h1 n
    _ = (s.card : ℝ) ^ n * t m ^ n := mul_pow _ _ _
    _ ≤ _ := by
        gcongr
        exact Finset.single_le_sum (f := fun k => t k ^ n) (fun k hk => pow_nonneg (ht k hk) n) hm

/-- The kind of a window. -/
def Paint.isDouble : Paint N → Bool
  | .leg _ _ => false
  | .tensor _ _ => true

/-- The size of the labels of a plane, zero for two equal colours. -/
def planeSize (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) (d : Bool)
    (w : Site →₀ ℝ) (σ : SpinConfiguration N) (a b : Fin N) : ℝ :=
  if a ≠ b then ‖planar a b d w σ / (unit i j ν R d : ℂ)‖ else 0

theorem planeSize_nonneg (R : ℕ) (d : Bool) (w : Site →₀ ℝ) (σ : SpinConfiguration N) (a b : Fin N) :
    0 ≤ planeSize i j ν R d w σ a b := by
  unfold planeSize
  split_ifs
  · exact norm_nonneg _
  · exact le_rfl

theorem coord_sq (a b : Fin N) (s : Spin N) : coord a b s ^ 2 =
    ((s.val a ^ 2 - s.val b ^ 2 : ℝ) : ℂ) + ((2 * (s.val a * s.val b) : ℝ) : ℂ) * Complex.I := by
  rw [coord]
  push_cast
  linear_combination (s.val b : ℂ) ^ 2 * Complex.I_sq

theorem planar_single (a b : Fin N) (w : Site →₀ ℝ) (σ : SpinConfiguration N) :
    |w.sum fun x r => r * (σ x).val a| ≤ ‖planar a b false w σ‖ := by
  refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
  rw [planar,Finsupp.sum,Finsupp.sum,Complex.re_sum]
  refine congrArg abs (Finset.sum_congr rfl fun x _ => ?_)
  rw [Complex.re_ofReal_mul]
  simp [coord]

theorem planar_mixed (a b : Fin N) (w : Site →₀ ℝ) (σ : SpinConfiguration N) :
    |w.sum fun x r => r * ((σ x).val a * (σ x).val b)| ≤ ‖planar a b true w σ‖ := by
  have h1 : |w.sum fun x r => r * (2 * ((σ x).val a * (σ x).val b))| ≤ ‖planar a b true w σ‖ := by
    refine le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _)
    rw [planar,Finsupp.sum,Finsupp.sum,Complex.im_sum]
    refine congrArg abs (Finset.sum_congr rfl fun x _ => ?_)
    rw [Complex.im_ofReal_mul]
    simp only [ite_true,coord_sq,Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,Complex.I_im,
      mul_one,zero_add]
  have h2 : (w.sum fun x r => r * (2 * ((σ x).val a * (σ x).val b))) =
      2 * w.sum fun x r => r * ((σ x).val a * (σ x).val b) := by
    rw [Finsupp.sum,Finsupp.sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h2,abs_mul,abs_two] at h1
  linarith [abs_nonneg (w.sum fun x r => r * ((σ x).val a * (σ x).val b))]

theorem planar_diagonal (a b : Fin N) (w : Site →₀ ℝ) (σ : SpinConfiguration N) :
    |w.sum fun x r => r * ((σ x).val a ^ 2 - (σ x).val b ^ 2)| ≤ ‖planar a b true w σ‖ := by
  refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
  rw [planar,Finsupp.sum,Finsupp.sum,Complex.re_sum]
  refine congrArg abs (Finset.sum_congr rfl fun x _ => ?_)
  rw [Complex.re_ofReal_mul]
  simp only [ite_true,coord_sq,Complex.add_re,Complex.ofReal_re,Complex.re_ofReal_mul,Complex.I_re,
    mul_zero,add_zero]

/-- A label of any colours is bounded by the labels of the planes. -/
theorem paint_size (hij : i ≠ j) (hb : 0 < double i j ν R') (hg : 0 < axial i j ν R') (L : ℕ)
    (d : Paint N) {H : ℝ} (hd : d.Pure) (hH : d.Small H) (σ : SpinConfiguration N) :
    ‖d.value i j ν L R' σ‖ ≤ 2 * H * ∑ a, ∑ b,
      planeSize i j ν R' d.isDouble (sample R' L d.window) σ a b := by
  have other (a : Fin N) : ∃ o, a ≠ o := by
    by_cases h : a = i
    · exact ⟨j,h ▸ hij⟩
    · exact ⟨i,h⟩
  have hp (e : Bool) (w : Site →₀ ℝ) (a b : Fin N) := planeSize_nonneg (i := i) (j := j) (ν := ν) R' e w σ a b
  have row (e : Bool) (w : Site →₀ ℝ) (a b : Fin N) : planeSize i j ν R' e w σ a b ≤
      ∑ b, planeSize i j ν R' e w σ a b :=
    Finset.single_le_sum (fun b _ => hp e w a b) (Finset.mem_univ b)
  cases d with
  | leg v f =>
    have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH.2 0)
    set w := sample R' L f with hw
    have hs : 0 < √(axial i j ν R') := Real.sqrt_pos.mpr hg
    have e1 : (Paint.leg v f).value i j ν L R' σ = ∑ a, v a *
        (((w.sum fun x r => r * (σ x).val a) * √2 / √(axial i j ν R') : ℝ) : ℂ) := by
      change (w.sum fun x r => (r : ℂ) * ∑ a, v a * ((σ x).val a : ℂ)) / ((√(axial i j ν R') / √2 : ℝ) : ℂ) = _
      simp only [Finsupp.sum]
      push_cast
      simp only [Finset.mul_sum,Finset.sum_mul,Finset.sum_div]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
      field_simp
    rw [e1]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    obtain ⟨o,ho⟩ := other a
    have h1 := planar_single a o w σ
    have h2 : planeSize i j ν R' false w σ a o = ‖planar a o false w σ‖ / √(axial i j ν R') := by
      rw [planeSize,ite_eq_left ho,norm_div,unit]
      simp only [Bool.false_eq_true,ite_false,Complex.norm_real,Real.norm_of_nonneg hs.le]
    have h3 : √2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    calc _ = ‖v a‖ * (|w.sum fun x r => r * (σ x).val a| * √2 / √(axial i j ν R')) := by
          rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos hs,
            abs_of_nonneg (Real.sqrt_nonneg 2)]
      _ ≤ H * (‖planar a o false w σ‖ * 2 / √(axial i j ν R')) := by
          gcongr
          exact hH.1 a
      _ = 2 * H * planeSize i j ν R' false w σ a o := by rw [h2]; ring
      _ ≤ _ := by
          have := row false w a o
          gcongr
          exact this
  | tensor T f =>
    have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH.2 0)
    set w := sample R' L f with hw
    let o := i
    have e2 (s : Spin N) : ∑ a, ∑ b, T a b * ((s.val a : ℂ) * s.val b) =
        ∑ a, ((∑ b, (if a ≠ b then T a b * ((s.val a * s.val b : ℝ) : ℂ) else 0)) +
          T a a * ((s.val a ^ 2 - s.val o ^ 2 : ℝ) : ℂ)) := by
      have h1 : ∑ a, T a a * ((s.val a ^ 2 - s.val o ^ 2 : ℝ) : ℂ) = ∑ a, T a a * ((s.val a : ℂ) * s.val a) := by
        have h2 : ∑ a, T a a * ((s.val o ^ 2 : ℝ) : ℂ) = 0 := by
          rw [← Finset.sum_mul]
          have : ∑ a, T a a = 0 := hd.2
          rw [this,zero_mul]
        rw [← sub_zero (∑ a, T a a * ((s.val a : ℂ) * s.val a)),← h2,← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => by push_cast; ring
      rw [Finset.sum_add_distrib,h1,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h3 (b : Fin N) : T a b * ((s.val a : ℂ) * s.val b) =
          (if a ≠ b then T a b * ((s.val a * s.val b : ℝ) : ℂ) else 0) +
            if a = b then T a a * ((s.val a : ℂ) * s.val a) else 0 := by
        by_cases hab : a = b
        · subst hab
          simp
        · simp only [ne_eq,hab,not_false_eq_true,ite_true,ite_false,add_zero]
          push_cast
          ring
      rw [Finset.sum_congr rfl fun b _ => h3 b,Finset.sum_add_distrib,Finset.sum_ite_eq,
        ite_eq_left (Finset.mem_univ a)]
    have e1 : (Paint.tensor T f).value i j ν L R' σ = ∑ a,
        ((∑ b, (if a ≠ b then T a b * (((w.sum fun x r => r * ((σ x).val a * (σ x).val b)) /
          double i j ν R' : ℝ) : ℂ) else 0)) +
            T a a * (((w.sum fun x r => r * ((σ x).val a ^ 2 - (σ x).val o ^ 2)) / double i j ν R' : ℝ) : ℂ)) := by
      change (w.sum fun x r => (r : ℂ) * ∑ a, ∑ b, T a b * (((σ x).val a : ℂ) * (σ x).val b)) /
        ((double i j ν R' : ℝ) : ℂ) = _
      simp only [e2,Finsupp.sum]
      push_cast
      simp only [Finset.mul_sum,Finset.sum_div,mul_add,Finset.sum_add_distrib,add_div]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs
        · refine Finset.sum_congr rfl fun x _ => ?_
          ring
        · simp
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
        ring
    have h2 {a b : Fin N} (hab : a ≠ b) : planeSize i j ν R' true w σ a b =
        ‖planar a b true w σ‖ / double i j ν R' := by
      rw [planeSize,ite_eq_left hab,norm_div,unit]
      simp only [ite_true,Complex.norm_real,Real.norm_of_nonneg hb.le]
    rw [e1]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have k1 : ‖∑ b, (if a ≠ b then T a b * (((w.sum fun x r => r * ((σ x).val a * (σ x).val b)) /
        double i j ν R' : ℝ) : ℂ) else 0)‖ ≤ H * ∑ b, planeSize i j ν R' true w σ a b := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      split_ifs with hab
      · rw [h2 hab,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hb]
        have := planar_mixed a b w σ
        gcongr
        exact hH.1 a b
      · rw [norm_zero]
        exact mul_nonneg hH0 (hp true w a b)
    have k2 : ‖T a a * (((w.sum fun x r => r * ((σ x).val a ^ 2 - (σ x).val o ^ 2)) / double i j ν R' : ℝ) : ℂ)‖ ≤
        H * ∑ b, planeSize i j ν R' true w σ a b := by
      by_cases hao : a = o
      · have h0 : (w.sum fun x r => r * ((σ x).val a ^ 2 - (σ x).val o ^ 2)) = 0 := by
          rw [hao]
          simp [Finsupp.sum]
        rw [h0,zero_div,Complex.ofReal_zero,mul_zero,norm_zero]
        exact mul_nonneg hH0 (Finset.sum_nonneg fun b _ => hp true w a b)
      · have h3 := planar_diagonal a o w σ
        have h4 := row true w a o
        rw [h2 hao] at h4
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hb]
        calc _ ≤ H * (‖planar a o true w σ‖ / double i j ν R') := by gcongr; exact hH.1 a a
          _ ≤ _ := by gcongr
    refine (norm_add_le _ _).trans ((add_le_add k1 k2).trans_eq ?_)
    change _ = 2 * H * ∑ b, planeSize i j ν R' true w σ a b
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
