module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Capacity.Cut
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Target
import Mathlib.Tactic

/-! The upper half of the capacity formula, steep/capacity.md (1): the prediction of a site
from the spins of a coordinate box has at most the energy of any extension of the Newton
potential of the site from a neighbourhood of the box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open Filter MeasureTheory Set
open QuantumFieldTheory.SpinField.OrderedPhase
open Newton (Space laplacian continuous_laplacian)
open Tensor (point corner)
open Chain (sample collar far bump)
open Duration (unit window)
open Ratio (against)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

namespace Capacity

/-- The reading of a site by the spins of a box. -/
theorem against_site (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) {l u : Fin 3 → ℝ} {y : Space} {ψ : Space → ℝ} {O : Set Space}
    (hO : IsOpen O) (hB : {x : Space | ∀ k, l k ≤ x k ∧ x k ≤ u k} ⊆ O) (hψ : ContDiff ℝ 2 ψ)
    (hc : HasCompactSupport ψ) (hy : y ∉ closure O) (he : ∀ x ∈ O, ψ x = ‖x - y‖⁻¹) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ R : ℕ in atTop, ∀ (A : Finset Site) (U : SpinConfiguration N → ℂ),
      Continuous U → (∀ σ τ, EqOn σ τ (A : Set Site) → U σ = U τ) →
        (∀ x ∈ A, ∀ k, l k ≤ point R x k ∧ point R x k ≤ u k) →
          |against i j ν U (unit (corner R y))| ≤ √(square ν U) * √(axial i j ν R *
            ((4 * Real.pi)⁻¹ * (∫ x, ‖fderiv ℝ ψ x‖ ^ 2) + ε)) := by
  obtain ⟨δ, p, M₀, hδ, hpy, hcut⟩ := exists_cut hO hB hψ hc hy he
  obtain ⟨K, hK, -, hfar⟩ := Chain.exists_window_bound
  have hpi := Real.pi_pos
  let E := (4 * Real.pi)⁻¹ * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2
  have hE : 0 ≤ E := mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _)
  let τ := √(E + ε) - √(E + ε / 2)
  have hτ : 0 < τ := sub_pos.mpr (Real.sqrt_lt_sqrt (by positivity) (by linarith))
  let κ := 6912 * Real.pi * K ^ 2
  have hκ : 0 < κ := by positivity
  let η := min (ε / 2) (τ ^ 2 / 32)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_ge (max M₀ (κ / (τ ^ 2 / 32)))
  let M : ℝ := m
  obtain ⟨hM1, hM2, hψM, c, χ, hc0, hχ, hsum⟩ := hcut M ((le_max_left _ _).trans hm)
  have hM0 : 0 < M := by linarith
  have hκM : κ / M ≤ τ ^ 2 / 32 := by
    have h1 : κ / (τ ^ 2 / 32) ≤ M := (le_max_right _ _).trans hm
    rw [div_le_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ hM0]
    linarith
  let L := 2 * m
  have hLM : (L:ℝ) = 2 * M := by simp only [L, M]; push_cast; ring
  have hL : 1 ≤ L := by
    have : (1:ℝ) ≤ L := by rw [hLM]; linarith
    exact_mod_cast this
  have hyn := norm_nonneg y
  -- the density of the function
  let k (x : Space) : ℝ := -(4 * Real.pi)⁻¹ * laplacian ψ x
  have hk : Continuous k := continuous_const.mul (continuous_laplacian hψ)
  have hks : tsupport k ⊆ Metric.ball 0 L := by
    refine (tsupport_mul_subset_right (f := fun _ => -(4 * Real.pi)⁻¹) (g := laplacian ψ)).trans
      ((Chain.tsupport_laplacian ψ).trans (hψM.trans (Metric.ball_subset_ball ?_)))
    rw [hLM]; linarith
  have hkI (z : Space) : ∫ x, k x * ‖x - z‖⁻¹ = ψ z := by
    simp only [k, mul_assoc]
    rw [integral_const_mul, Tensor.integral_laplacian_inv hψ hc]
    field_simp
  have hkE : ∫ x, k x * ψ x = E := by
    simp only [k, mul_assoc]
    rw [integral_const_mul, integral_laplacian_mul hψ hc]
    simp only [E]
    ring
  -- the window at the large radius
  have hfc : Continuous (far δ M y) := Chain.continuous_far hδ M y
  have hfr := Chain.far_region (M := M) (u := y) hδ (by linarith)
  have hf0 (x : Space) (hx : 3 / 2 * M < ‖x‖) : far δ M y x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h1 => by
      have := (hfr h1).2
      rw [sub_zero] at this
      linarith
  have hfs : tsupport (far δ M y) ⊆ Metric.ball 0 L := fun x hx => by
    have := (hfr hx).2
    rw [sub_zero] at this
    rw [mem_ball_zero_iff, hLM]
    linarith
  have hfK (x : Space) : |far δ M y x| ≤ K / M ^ 3 := hfar δ M y x hδ hM2
  have hfP : ∀ z ∈ Metric.closedBall (0 : Space) L, |∫ x, far δ M y x * ‖x - z‖⁻¹| ≤
      K / M ^ 3 * (2 * Real.pi * (2 * (2 * M)) ^ 2) := fun z hz =>
    abs_potential_le (by positivity) (fun x hx => hf0 x (by linarith)) hfK
      (by rw [← hLM]; exact mem_closedBall_zero_iff.mp hz)
  have hfE : 27 * (L:ℝ) ^ 3 * (K / M ^ 3) * (K / M ^ 3 * (2 * Real.pi * (2 * (2 * M)) ^ 2)) = κ / M := by
    rw [hLM]
    simp only [κ]
    field_simp
    ring
  have hside (q : Fin 3 × Bool) {R : ℕ} {A : Finset Site}
      (hA : ∀ x ∈ A, ∀ k, l k ≤ point R x k ∧ point R x k ≤ u k) :
      ∀ x ∈ A, (sign q : ℝ) * point R x q.1 ≤ face l u q := fun x hx => by
    have := height_nonpos.mpr (hA x hx) q
    rw [height] at this
    linarith
  have ev1 := null_bump (i := i) (j := j) hN h hij hq (u := y) (δ := δ) (L := L)
    (c := face l u p + height l u p y / 2) (c' := face l u p) (b := p.1) (e := sign p) hδ hL
    (by rw [hLM]; linarith) (sign_eq p) (by
      have h1 : height l u p y = sign p * y p.1 - face l u p := rfl
      linarith) (by linarith) hη
  have ev2 := Filter.eventually_all.mpr fun q => null_sample (i := i) (j := j) hN h hij hq
    (φ := χ q) (L := L) (c := face l u q + c) (c' := face l u q) (b := q.1) (e := sign q)
    (hχ q).1 (hχ q).2.1 hL (by rw [hLM]; exact (hχ q).2.2.1) (sign_eq q) (fun x hx => by
      have h1 := (hχ q).2.2.2 x hx
      rw [height] at h1
      linarith) (by linarith) hη
  filter_upwards [ev1, ev2, square_le_energy (i := i) (j := j) hN h hij hq hk hψ.continuous hL hks hkI hη,
    square_le_small (i := i) (j := j) hN h hij hq hfc hL hfs hfK hfP hη]
    with R h1 h2 h3 h4 A U hU hUl hA
  have hg := (Growth.profile h hij).pos R
  have hs := square_nonneg (ν := ν) U
  let T (w : Duration.Window) : ℝ := against i j ν U w
  let S := √(square ν U) * √(axial i j ν R)
  have hS : 0 ≤ S := by positivity
  have t1 : |T (bump δ y L R)| ≤ S * √η :=
    abs_le_of_sq hs hg.le (h1 A U hU hUl (hside p hA))
  have t2 (q) : |T (sample R L (laplacian (χ q)))| ≤ S * √η :=
    abs_le_of_sq hs hg.le (h2 q A U hU hUl (hside q hA))
  have t3 : |T (sample R L k)| ≤ S * √(E + η) := by
    refine (abs_against_le hU _).trans ?_
    simp only [S, mul_assoc]
    rw [← Real.sqrt_mul hg.le, ← hkE]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h3) (Real.sqrt_nonneg _)
  have t4 : |T (sample R L (far δ M y))| ≤ S * √(κ / M + η) := by
    refine (abs_against_le hU _).trans ?_
    simp only [S, mul_assoc]
    rw [← Real.sqrt_mul hg.le, ← hfE]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h4) (Real.sqrt_nonneg _)
  -- the expansion of the site
  have e1 : T (unit (corner R y)) = T (bump δ y L R) + T (sample R L fun x => collar δ (x - y)) := by
    have : T (bump δ y L R) = T (unit (corner R y)) - T (sample R L fun x => collar δ (x - y)) :=
      against_sub hU _ _
    linarith
  have e2 : T (sample R L fun x => collar δ (x - y)) = T (sample R L k) -
      (4 * Real.pi)⁻¹ * ∑ q, T (sample R L (laplacian (χ q))) - T (sample R L (far δ M y)) := by
    simp only [T, against_sample hU]
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [collar_density hψ hδ M y, hsum, ← Finset.sum_mul, ← Finset.sum_div]
    simp only [k]
    ring
  have t5 : |(4 * Real.pi)⁻¹ * ∑ q, T (sample R L (laplacian (χ q)))| ≤ S * √η := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have h5 : |∑ q, T (sample R L (laplacian (χ q)))| ≤ 6 * (S * √η) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun q _ => t2 q).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_univ]
      simp
    have h6 : (4 * Real.pi)⁻¹ * 6 ≤ 1 := by
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith [Real.pi_gt_three]
    calc _ ≤ (4 * Real.pi)⁻¹ * (6 * (S * √η)) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = (4 * Real.pi)⁻¹ * 6 * (S * √η) := by ring
      _ ≤ 1 * (S * √η) := mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = _ := one_mul _
  have q1 : √η ≤ τ / 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : η ≤ τ ^ 2 / 32 := min_le_right _ _
    nlinarith [sq_nonneg τ]
  have q2 : √(κ / M + η) ≤ τ / 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : η ≤ τ ^ 2 / 32 := min_le_right _ _
    linarith
  have q3 : √(E + η) ≤ √(E + ε / 2) :=
    Real.sqrt_le_sqrt (by linarith [min_le_left (ε / 2) (τ ^ 2 / 32)])
  have q4 : √η + √(E + η) + √η + √(κ / M + η) ≤ √(E + ε) := by
    have : τ = √(E + ε) - √(E + ε / 2) := rfl
    linarith
  change |T (unit (corner R y))| ≤ _
  rw [Real.sqrt_mul hg.le, ← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left q4 hS)
  rw [e1, e2]
  have a1 := abs_add_le (T (bump δ y L R)) (T (sample R L k) -
    (4 * Real.pi)⁻¹ * ∑ q, T (sample R L (laplacian (χ q))) - T (sample R L (far δ M y)))
  have a2 := abs_sub (T (sample R L k) - (4 * Real.pi)⁻¹ * ∑ q, T (sample R L (laplacian (χ q))))
    (T (sample R L (far δ M y)))
  have a3 := abs_sub (T (sample R L k)) ((4 * Real.pi)⁻¹ * ∑ q, T (sample R L (laplacian (χ q))))
  linarith

end Capacity

/-- The upper half of the capacity formula. -/
theorem capacity (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) : Capacity i j ν := by
  intro l u y ψ O hO hB hψ hc hy he ε hε
  filter_upwards [Capacity.against_site (i := i) (j := j) hN h hij hq hO hB hψ hc hy he hε] with R h1 S hS
  have hg := (Growth.profile h hij).pos R
  have hE : 0 ≤ (4 * Real.pi)⁻¹ * (∫ x, ‖fderiv ℝ ψ x‖ ^ 2) + ε :=
    add_nonneg (mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _)) hε.le
  let ρ (σ : SpinConfiguration N) (x : {x // x ∈ S}) : Spin N := σ x.1
  have hρ : Continuous ρ := continuous_pi fun x => continuous_apply x.1
  have hf : Continuous fun σ : SpinConfiguration N =>
      QuantumFieldTheory.SpinField.Critical.Charge.coord i j (σ (corner R y)) :=
    (QuantumFieldTheory.SpinField.Critical.Charge.continuous_coord i j).comp (continuous_apply _)
  have key := condExp_le (μ := ν.toMeasure) (ρ := ρ) hρ.measurable
    (hf.memLp_of_hasCompactSupport (.of_compactSpace _))
    (K := √(axial i j ν R * ((4 * Real.pi)⁻¹ * (∫ x, ‖fderiv ℝ ψ x‖ ^ 2) + ε))) (Real.sqrt_nonneg _)
    fun g hg' _ => by
      have h2 := h1 S (fun σ => g (ρ σ)) (hg'.comp hρ) (fun σ τ hs => congrArg g
        (funext fun x => hs (Finset.mem_coe.mpr x.2))) hS
      rw [mul_comm]
      refine le_trans (le_of_eq ?_) ((le_abs_self _).trans h2)
      rw [against]
      simp only [Duration.window_unit]
  rwa [Real.sq_sqrt (mul_nonneg hg.le hE)] at key

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
end
