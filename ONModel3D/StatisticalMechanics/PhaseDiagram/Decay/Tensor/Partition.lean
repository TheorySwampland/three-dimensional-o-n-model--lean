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

/-- The smooth cutoff to the region `c ≤ side p x`, equal to one for `2 * c ≤ side p x`. -/
def cutoff (c : ℝ) (p : Fin 3 × Bool) (x : Space) : ℝ :=
  Real.smoothTransition (side p x / c - 1)

/-- The sum of the cutoffs, modified where it is less than one so as to stay positive. -/
def total (c : ℝ) (x : Space) : ℝ :=
  ∑ p, cutoff c p x + (1 - Real.smoothTransition (∑ p, cutoff c p x))

variable {c : ℝ}

theorem contDiff_cutoff (c : ℝ) (p : Fin 3 × Bool) : ContDiff ℝ 2 (cutoff c p) :=
  Real.smoothTransition.contDiff.comp (((contDiff_side p).div_const c).sub contDiff_const)

theorem contDiff_total (c : ℝ) : ContDiff ℝ 2 (total c) := by
  have h : ContDiff ℝ 2 fun x => ∑ p, cutoff c p x :=
    ContDiff.sum fun p _ => contDiff_cutoff c p
  exact h.add (contDiff_const.sub (Real.smoothTransition.contDiff.comp h))

theorem cutoff_nonneg (c : ℝ) (p : Fin 3 × Bool) (x : Space) : 0 ≤ cutoff c p x :=
  Real.smoothTransition.nonneg _

theorem total_pos (c : ℝ) (x : Space) : 0 < total c x := by
  have h : 0 ≤ ∑ p, cutoff c p x := Finset.sum_nonneg fun p _ => cutoff_nonneg c p x
  have hl := Real.smoothTransition.le_one (∑ p, cutoff c p x)
  rcases h.eq_or_lt with h | h
  · rw [total,← h,Real.smoothTransition.zero]
    norm_num
  · unfold total
    linarith

theorem le_side_of_cutoff (hc : 0 < c) {p : Fin 3 × Bool} {x : Space} (h : cutoff c p x ≠ 0) :
    c ≤ side p x := by
  by_contra! hs
  apply h
  apply Real.smoothTransition.zero_of_nonpos
  linarith [(div_lt_one hc).mpr hs]

theorem cutoff_eq_one (hc : 0 < c) {p : Fin 3 × Bool} {x : Space} (h : 2 * c ≤ side p x) :
    cutoff c p x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  linarith [(le_div_iff₀ hc).mpr h]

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
  have h1 := cutoff_eq_one hc (show 2 * c ≤ side p x by linarith)
  have h : 1 ≤ ∑ p, cutoff c p x := by
    rw [← h1]
    exact Finset.single_le_sum (fun q _ => cutoff_nonneg c q x) (Finset.mem_univ p)
  rw [total,Real.smoothTransition.one_of_one_le h,sub_self,add_zero]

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

/-- Splitting a test function supported off the origin by the sign of a coordinate. -/
theorem exists_split {φ : Space → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (h0 : (0:Space) ∉ tsupport φ) :
    ∃ (c : ℝ) (ψ : Fin 3 × Bool → Space → ℝ), 0 < c ∧
      (∀ p, ContDiff ℝ 2 (ψ p) ∧ HasCompactSupport (ψ p) ∧ tsupport (ψ p) ⊆ tsupport φ ∧
        ∀ x ∈ tsupport (ψ p), c ≤ (if p.2 then x p.1 else -x p.1)) ∧
      ∀ x, laplacian φ x = ∑ p, laplacian (ψ p) x := by
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp (isClosed_tsupport φ).isOpen_compl 0 h0
  have hp : 0 < r / 4 := by linarith
  let ψ (p : Fin 3 × Bool) (x : Space) : ℝ := φ x * (cutoff (r/4) p x / total (r/4) x)
  have hψ (p) : ContDiff ℝ 2 (ψ p) :=
    hφ.mul ((contDiff_cutoff _ p).div (contDiff_total _) fun x => (total_pos _ x).ne')
  have he : φ = fun x => ∑ p, ψ p x := by
    funext x
    rw [← Finset.mul_sum,← Finset.sum_div]
    by_cases hx : x ∈ tsupport φ
    · have hn : r ≤ ‖x‖ := by
        by_contra! hn
        exact hb (mem_ball_zero_iff.mpr hn) hx
      rw [← total_eq_sum hp (by linarith),div_self (total_pos _ x).ne',mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
  refine ⟨r/4,ψ,hp,fun p => ⟨hψ p,hc.mul_right,tsupport_mul_subset_left,?_⟩,fun x => ?_⟩
  · have hs : IsClosed {x : Space | r/4 ≤ side p x} :=
      isClosed_le continuous_const (contDiff_side p).continuous
    refine fun x hx => closure_minimal (fun y hy => ?_) hs hx
    refine le_side_of_cutoff hp fun h => hy ?_
    simp only [ψ,h,zero_div,mul_zero]
  · conv_lhs => rw [he]
    exact laplacian_sum hψ x

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor
end
