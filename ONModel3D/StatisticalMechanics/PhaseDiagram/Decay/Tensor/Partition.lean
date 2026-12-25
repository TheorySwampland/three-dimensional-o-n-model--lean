module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonFluxAngular
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! A test function supported off the origin splits into six test functions,
each supported in a half-space on one side of a coordinate plane, with the
same total Laplacian. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor

open QuantumFieldTheory.SpinField.OrderedPhase
open Newton (Space laplacian divField)

/-- The coordinate `x k` with a sign. -/
def side (p : Fin 3 × Bool) (x : Space) : ℝ := if p.2 then x p.1 else -x p.1

theorem contDiff_side (p : Fin 3 × Bool) : ContDiff ℝ 2 (side p) := by
  have h : ContDiff ℝ 2 fun x : Space => x p.1 :=
    (EuclideanSpace.proj p.1 : Space →L[ℝ] ℝ).contDiff
  unfold side
  split_ifs
  · exact h
  · exact h.neg

section Family

variable {ι : Type*} [Fintype ι] {H : ι → Space → ℝ} {c : ℝ}

/-- The smooth cutoff to the region `c ≤ H p x`, equal to one for `2 * c ≤ H p x`. -/
def ramp (H : ι → Space → ℝ) (c : ℝ) (p : ι) (x : Space) : ℝ :=
  Real.smoothTransition (H p x / c - 1)

/-- The sum of the cutoffs, modified where it is less than one so as to stay positive. -/
def whole (H : ι → Space → ℝ) (c : ℝ) (x : Space) : ℝ :=
  ∑ p, ramp H c p x + (1 - Real.smoothTransition (∑ p, ramp H c p x))

omit [Fintype ι] in
theorem contDiff_ramp (hH : ∀ p, ContDiff ℝ 2 (H p)) (c : ℝ) (p : ι) : ContDiff ℝ 2 (ramp H c p) :=
  Real.smoothTransition.contDiff.comp (((hH p).div_const c).sub contDiff_const)

theorem contDiff_whole (hH : ∀ p, ContDiff ℝ 2 (H p)) (c : ℝ) : ContDiff ℝ 2 (whole H c) := by
  have h : ContDiff ℝ 2 fun x => ∑ p, ramp H c p x :=
    ContDiff.sum fun p _ => contDiff_ramp hH c p
  exact h.add (contDiff_const.sub (Real.smoothTransition.contDiff.comp h))

omit [Fintype ι] in
theorem ramp_nonneg (H : ι → Space → ℝ) (c : ℝ) (p : ι) (x : Space) : 0 ≤ ramp H c p x :=
  Real.smoothTransition.nonneg _

theorem whole_pos (H : ι → Space → ℝ) (c : ℝ) (x : Space) : 0 < whole H c x := by
  have h : 0 ≤ ∑ p, ramp H c p x := Finset.sum_nonneg fun p _ => ramp_nonneg H c p x
  have hl := Real.smoothTransition.le_one (∑ p, ramp H c p x)
  rcases h.eq_or_lt with h | h
  · rw [whole,← h,Real.smoothTransition.zero]
    norm_num
  · unfold whole
    linarith

omit [Fintype ι] in
theorem le_of_ramp (hc : 0 < c) {p : ι} {x : Space} (h : ramp H c p x ≠ 0) : c ≤ H p x := by
  by_contra! hs
  apply h
  apply Real.smoothTransition.zero_of_nonpos
  linarith [(div_lt_one hc).mpr hs]

omit [Fintype ι] in
theorem ramp_eq_one (hc : 0 < c) {p : ι} {x : Space} (h : 2 * c ≤ H p x) : ramp H c p x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  linarith [(le_div_iff₀ hc).mpr h]

theorem whole_eq_sum (hc : 0 < c) {x : Space} (hx : ∃ p, 2 * c ≤ H p x) :
    whole H c x = ∑ p, ramp H c p x := by
  obtain ⟨p,hp⟩ := hx
  have h1 := ramp_eq_one hc hp
  have h : 1 ≤ ∑ p, ramp H c p x := by
    rw [← h1]
    exact Finset.single_le_sum (fun q _ => ramp_nonneg H c q x) (Finset.mem_univ p)
  rw [whole,Real.smoothTransition.one_of_one_le h,sub_self,add_zero]

/-- On a compact set where some height is positive, some height has a common lower bound. -/
theorem exists_height (hH : ∀ p, Continuous (H p)) {K : Set Space} (hK : IsCompact K)
    (h0 : ∀ x ∈ K, ∃ p, 0 < H p x) : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∃ p, 2 * c ≤ H p x := by
  let F (x : Space) : ℝ := ∑ p, max (H p x) 0
  have hF : Continuous F := continuous_finsetSum _ fun p _ => (hH p).max continuous_const
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1,one_pos,fun x hx => absurd hx (Set.notMem_empty x)⟩
  obtain ⟨y,hy,hmin⟩ := hK.exists_isMinOn hne hF.continuousOn
  have hpos : 0 < F y := by
    obtain ⟨p,hp⟩ := h0 y hy
    exact Finset.sum_pos' (fun q _ => le_max_right _ _) ⟨p,Finset.mem_univ p,lt_max_of_lt_left hp⟩
  let n : ℝ := Fintype.card ι + 1
  have hn : 0 < n := by positivity
  refine ⟨F y / (2 * n),by positivity,fun x hx => ?_⟩
  by_contra! h1
  have h2 (p : ι) : max (H p x) 0 ≤ F y / n := by
    have h3 : 2 * (F y / (2 * n)) = F y / n := by field_simp
    exact max_le (by rw [← h3]; exact (h1 p).le) (by positivity)
  have h3 : F x ≤ Fintype.card ι * (F y / n) := by
    refine (Finset.sum_le_sum fun p _ => h2 p).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have h4 : (Fintype.card ι : ℝ) * (F y / n) < F y := by
    rw [mul_div_assoc',div_lt_iff₀ hn]
    simp only [n]
    linarith
  exact absurd (hmin hx) (not_le.mpr (h3.trans_lt h4))

end Family

/-- The smooth cutoff to the region `c ≤ side p x`, equal to one for `2 * c ≤ side p x`. -/
abbrev cutoff (c : ℝ) : Fin 3 × Bool → Space → ℝ := ramp side c

/-- The sum of the cutoffs, modified where it is less than one so as to stay positive. -/
abbrev total (c : ℝ) : Space → ℝ := whole side c

variable {c : ℝ}

theorem contDiff_cutoff (c : ℝ) (p : Fin 3 × Bool) : ContDiff ℝ 2 (cutoff c p) :=
  contDiff_ramp contDiff_side c p

theorem contDiff_total (c : ℝ) : ContDiff ℝ 2 (total c) := contDiff_whole contDiff_side c

theorem cutoff_nonneg (c : ℝ) (p : Fin 3 × Bool) (x : Space) : 0 ≤ cutoff c p x :=
  ramp_nonneg side c p x

theorem total_pos (c : ℝ) (x : Space) : 0 < total c x := whole_pos side c x

theorem le_side_of_cutoff (hc : 0 < c) {p : Fin 3 × Bool} {x : Space} (h : cutoff c p x ≠ 0) :
    c ≤ side p x := le_of_ramp hc h

theorem cutoff_eq_one (hc : 0 < c) {p : Fin 3 × Bool} {x : Space} (h : 2 * c ≤ side p x) :
    cutoff c p x = 1 := ramp_eq_one hc h

/-- Away from the origin some signed coordinate is large. -/
theorem exists_side {r : ℝ} (hr : 0 < r) {x : Space} (hx : r ≤ ‖x‖) : ∃ p, r / 2 ≤ side p x := by
  by_contra! h
  have hk (k : Fin 3) : (x k)^2 ≤ (r/2)^2 := by
    have h1 := h (k,true)
    have h2 := h (k,false)
    simp only [side,ite_true,Bool.false_eq_true,ite_false] at h1 h2
    exact sq_le_sq' (by linarith) h1.le
  have hn := EuclideanSpace.real_norm_sq_eq x
  rw [Fin.sum_univ_three] at hn
  nlinarith [hk 0,hk 1,hk 2,pow_le_pow_left₀ hr.le hx 2,pow_pos hr 2]

theorem total_eq_sum (hc : 0 < c) {x : Space} (hx : 4 * c ≤ ‖x‖) :
    total c x = ∑ p, cutoff c p x := by
  obtain ⟨p,hp⟩ := exists_side (by linarith) hx
  exact whole_eq_sum hc ⟨p,by linarith⟩

/-- The Laplacian of a finite sum. -/
theorem laplacian_sum {ι : Type*} [Fintype ι] {ψ : ι → Space → ℝ}
    (h : ∀ p, ContDiff ℝ 2 (ψ p)) (x : Space) :
    laplacian (fun x => ∑ p, ψ p x) x = ∑ p, laplacian (ψ p) x := by
  have hs {u : ι → Space → ℝ} (hu : ∀ p, Differentiable ℝ (u p)) (i : Fin 3) :
      Newton.slope (fun x => ∑ p, u p x) i = fun x => ∑ p, Newton.slope (u p) i x := by
    funext x
    rw [Newton.slope,fderiv_fun_sum fun p _ => hu p x]
    exact sum_apply _ _ _
  simp only [laplacian,divField]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hs (fun p => (h p).differentiable two_ne_zero) i,
    hs (fun p => (Newton.contDiff_slope (h p) i).differentiable one_ne_zero) i]

/-- Splitting a test function by a finite family of heights, one of which is positive at
every point of the support. -/
theorem exists_split_family {ι : Type*} [Fintype ι] {H : ι → Space → ℝ}
    (hH : ∀ p, ContDiff ℝ 2 (H p)) {φ : Space → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (h0 : ∀ x ∈ tsupport φ, ∃ p, 0 < H p x) :
    ∃ (c : ℝ) (ψ : ι → Space → ℝ), 0 < c ∧
      (∀ p, ContDiff ℝ 2 (ψ p) ∧ HasCompactSupport (ψ p) ∧ tsupport (ψ p) ⊆ tsupport φ ∧
        ∀ x ∈ tsupport (ψ p), c ≤ H p x) ∧
      ∀ x, laplacian φ x = ∑ p, laplacian (ψ p) x := by
  obtain ⟨c,hp,hb⟩ := exists_height (fun p => (hH p).continuous) hc h0
  let ψ (p : ι) (x : Space) : ℝ := φ x * (ramp H c p x / whole H c x)
  have hψ (p) : ContDiff ℝ 2 (ψ p) :=
    hφ.mul ((contDiff_ramp hH _ p).div (contDiff_whole hH _) fun x => (whole_pos H _ x).ne')
  have he : φ = fun x => ∑ p, ψ p x := by
    funext x
    rw [← Finset.mul_sum,← Finset.sum_div]
    by_cases hx : x ∈ tsupport φ
    · rw [← whole_eq_sum hp (hb x hx),div_self (whole_pos H _ x).ne',mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
  refine ⟨c,ψ,hp,fun p => ⟨hψ p,hc.mul_right,tsupport_mul_subset_left,?_⟩,fun x => ?_⟩
  · have hs : IsClosed {x : Space | c ≤ H p x} := isClosed_le continuous_const (hH p).continuous
    refine fun x hx => closure_minimal (fun y hy => ?_) hs hx
    refine le_of_ramp hp fun h => hy ?_
    simp only [ψ,h,zero_div,mul_zero]
  · conv_lhs => rw [he]
    exact laplacian_sum hψ x

/-- Splitting a test function supported off the origin by the sign of a coordinate. -/
theorem exists_split {φ : Space → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (h0 : (0:Space) ∉ tsupport φ) :
    ∃ (c : ℝ) (ψ : Fin 3 × Bool → Space → ℝ), 0 < c ∧
      (∀ p, ContDiff ℝ 2 (ψ p) ∧ HasCompactSupport (ψ p) ∧ tsupport (ψ p) ⊆ tsupport φ ∧
        ∀ x ∈ tsupport (ψ p), c ≤ (if p.2 then x p.1 else -x p.1)) ∧
      ∀ x, laplacian φ x = ∑ p, laplacian (ψ p) x :=
  exists_split_family contDiff_side hφ hc fun x hx => by
    have hn : x ≠ 0 := fun h => h0 (h ▸ hx)
    obtain ⟨p,hp⟩ := exists_side (norm_pos_iff.mpr hn) le_rfl
    exact ⟨p,(half_pos (norm_pos_iff.mpr hn)).trans_le hp⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor
end
