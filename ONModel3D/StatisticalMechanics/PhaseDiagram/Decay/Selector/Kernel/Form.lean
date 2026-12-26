module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Kernel.Line

/-! The excess is a positive quadratic form on the reflected pairs. Once the two
diagonal entries vanish, testing the sum and the difference makes the mixed entries
vanish. No pointwise sign of the excess is needed away from an axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Kernel

open Finset MeasureTheory Filter
open Fat
open Mass (Space)
open QFTInfra.LatticeMaximalCorrelation (signedPermutation)
open scoped Classical ENNReal Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {p q : Space} {a : Fin 3} {m : ℝ}

theorem image_other (a : Fin 3) (m : ℝ) (p : Space) (l : Fin 3) (hl : l ≠ a) :
    Chain.image a m p l = p l := by simp [Chain.image, Chain.slide, hl]

theorem image_twice (a : Fin 3) (m : ℝ) (p : Space) :
    Chain.image a m (Chain.image a m p) = p := by
  ext l
  by_cases hl : l = a
  · rw [hl, Chain.image_self, Chain.image_self]
    ring
  · rw [image_other _ _ _ _ hl, image_other _ _ _ _ hl]

theorem cross_norm (hpq : p a = q a) (m : ℝ) :
    ‖p - Chain.image a m q‖ = ‖q - Chain.image a m p‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine congrArg Real.sqrt (sum_congr rfl fun l _ => ?_)
  rw [PiLp.sub_apply, PiLp.sub_apply]
  by_cases hl : l = a
  · rw [hl, Chain.image_self, Chain.image_self, hpq]
  · rw [image_other _ _ _ _ hl, image_other _ _ _ _ hl, norm_sub_rev]

theorem cross_eq (h : Threshold.BoundaryState β ν) (i j : Fin N) (hpq : p a = q a)
    (m : ℝ) (R : ℕ) : excess i j ν p (Chain.image a m q) R = excess i j ν q (Chain.image a m p) R := by
  let s := fun l : Fin 3 => if l = a then (1 : ℤ) else -1
  have hs (l) : s l = 1 ∨ s l = -1 := by unfold s; split_ifs <;> simp
  have h1 : signedPermutation (Equiv.refl _) s (Tensor.corner R (Chain.image a m q) - Tensor.corner R p) =
      Tensor.corner R (Chain.image a m p) - Tensor.corner R q := by
    funext l
    by_cases hl : l = a
    · simp [hl, signedPermutation, s, Tensor.corner, Chain.image_self, hpq]
    · simp [signedPermutation, s, Tensor.corner, image_other _ _ _ _ hl, hl]
  simp only [excess, cross_norm hpq, Chain.read, List.map_cons, List.map_nil, Chain.Piece.atom,
    Chain.mean_bare, Growth.table_double h.stationary]
  rw [← h1, Growth.charge_symm h _ hs]

theorem form_pair (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : Chain.IsFree i j ν)
    (hp : p a < m) (hq : q a < m) (hpq : p a = q a) (s : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R in atTop, -η ≤ excess i j ν p (Chain.image a m p) R +
      2 * s * excess i j ν p (Chain.image a m q) R + s ^ 2 * excess i j ν q (Chain.image a m q) R := by
  let u := ![p, q]
  let c := ![(1 : ℝ), s]
  have h1 (k : Fin 2) : u k a < m := by fin_cases k; exacts [hp, hq]
  filter_upwards [Chain.reserve h hij hf c h1 hη] with R hR
  change -η ≤ ∑ k, ∑ l, c k * c l * excess i j ν (u k) (Chain.image a m (u l)) R at hR
  simp only [Fin.sum_univ_two, c, u, Matrix.cons_val_zero, Matrix.cons_val_one] at hR
  rw [← cross_eq h i j hpq m R] at hR
  linarith

theorem reflected_limit (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hf : Chain.IsFree i j ν) (hh : Hit.TubeBound h i j) (ht : Generated h i j)
    (hp : p a < m) (hq : q a < m) (hpq : p a = q a) :
    Tendsto (excess i j ν p (Chain.image a m q)) atTop (𝓝 0) := by
  have h1 (u : Space) (hu : u a < m) : Tendsto (excess i j ν u (Chain.image a m u)) atTop (𝓝 0) :=
    line_limit h hij hf hh ht (a := a) (fun l hl => (image_other a m u l hl).symm)
      (by rw [Chain.image_self]; linarith)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [(h1 p hp).eventually_lt_const (half_pos hε),
    (h1 q hq).eventually_lt_const (half_pos hε), form_pair h hij hf hp hq hpq 1 hε,
    form_pair h hij hf hp hq hpq (-1) hε] with R h2 h3 h4 h5
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith

theorem pair_limit (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hf : Chain.IsFree i j ν) (hh : Hit.TubeBound h i j) (ht : Generated h i j)
    (hp : p a < q a) : Tendsto (excess i j ν p q) atTop (𝓝 0) := by
  let b := (p a + q a) / 2
  have h1 : p a < b := by unfold b; linarith
  have h2 : p a = Chain.image a b q a := by rw [Chain.image_self]; unfold b; ring
  have h3 := reflected_limit h hij hf hh ht h1 (h2 ▸ h1) h2
  rwa [image_twice] at h3

/-- Vanishing of the full residual kernel from the circle tables. -/
theorem exhausted_of_generated (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hf : Chain.IsFree i j ν) (hh : Hit.TubeBound h i j) (ht : Generated h i j) : Exhausted i j ν := by
  intro p q hpq
  obtain ⟨a, ha⟩ : ∃ l, p l ≠ q l := by
    by_contra! he
    exact hpq (PiLp.ext he)
  rcases lt_or_gt_of_ne ha with hlt | hlt
  · exact pair_limit h hij hf hh ht hlt
  · refine (pair_limit h hij hf hh ht hlt).congr fun R => ?_
    have he : Chain.read i j ν [.pole true p, .pole false q] R =
        Chain.read i j ν [.pole true q, .pole false p] R := by
      rw [← Chain.read_flip]
      exact Chain.read_perm (.swap _ _ _)
    rw [excess, he, norm_sub_rev]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Kernel
end
