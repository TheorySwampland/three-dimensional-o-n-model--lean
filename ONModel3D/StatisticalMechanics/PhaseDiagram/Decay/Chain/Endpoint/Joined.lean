module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Mixture

/-! The Cauchy inequality averaged over the first mark, in terms of the means of the three
moments over independent marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Tensor (corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {q₀ b : Space} {κ δ : ℝ} {n R : ℕ} {p : Fin n → ℝ}

/-- The weighted first moment. -/
def massWeight (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) (b x : Space) : ℝ :=
  ‖x‖ * ‖b‖ * mass i j ν R 0 b x

/-- The weighted second moment. -/
def pairWeight (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) (b : Space)
    (w : Space × Space) : ℝ := ‖w.1‖ * ‖w.2‖ * ‖b‖ * (|swing i j ν R 0 b w.1 w.2| / 4)

/-- The weighted third moment. -/
def tripleWeight (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) (b : Space)
    (w : Space × Space × Space) : ℝ :=
  ‖w.1‖ * ‖w.2.1‖ * ‖w.2.2‖ * ‖b‖ * cost i j ν R 0 b w.1 w.2.1 w.2.2

theorem measurable_massWeight (R : ℕ) (b : Space) : Measurable (massWeight i j ν R b) :=
  (measurable_norm.mul_const _).mul (measurable_mass 0 b)

theorem measurable_pairWeight (R : ℕ) (b : Space) : Measurable (pairWeight i j ν R b) := by
  have h1 : (fun w : Space × Space => swing i j ν R 0 b w.1 w.2) =
      (fun s : Site × Site => turn i j ν (corner R (0:Space)) (corner R b) s.1 s.2 /
        (double i j ν R ^ 2 * axial i j ν R)) ∘ fun w => (corner R w.1,corner R w.2) := rfl
  have h2 : Measurable fun w : Space × Space => swing i j ν R 0 b w.1 w.2 := by
    rw [h1]
    exact (measurable_of_countable _).comp (((Tensor.measurable_corner R).comp measurable_fst).prodMk
      ((Tensor.measurable_corner R).comp measurable_snd))
  exact ((measurable_fst.norm.mul measurable_snd.norm).mul_const _).mul (h2.abs.div_const _)

theorem measurable_tripleWeight (R : ℕ) (b : Space) : Measurable (tripleWeight i j ν R b) := by
  have h1 : (fun w : Space × Space × Space => cost i j ν R 0 b w.1 w.2.1 w.2.2) =
      (fun s : Site × Site × Site => third i j ν (corner R (0:Space)) (corner R b) s.1 s.2.1 s.2.2 /
        (double i j ν R ^ 3 * axial i j ν R)) ∘
          fun w => (corner R w.1,corner R w.2.1,corner R w.2.2) := rfl
  have hc := Tensor.measurable_corner R
  have h2 : Measurable fun w : Space × Space × Space => cost i j ν R 0 b w.1 w.2.1 w.2.2 := by
    rw [h1]
    exact (measurable_of_countable _).comp ((hc.comp measurable_fst).prodMk
      ((hc.comp measurable_snd.fst).prodMk (hc.comp measurable_snd.snd)))
  exact (((measurable_fst.norm.mul measurable_snd.fst.norm).mul measurable_snd.snd.norm).mul_const _).mul
    h2

private theorem mul_four {a b c d A B C D : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h1 : a ≤ A) (h2 : b ≤ B) (h3 : c ≤ C) (h4 : d ≤ D) : a * b * c * d ≤ A * B * C * D := by
  have := ha.trans h1
  have := hb.trans h2
  have := hc.trans h3
  gcongr

variable (hS : Steps q₀ b κ δ)
include hS

theorem mass_integrable (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R s : ℕ) :
    Integrable (massWeight i j ν R b) (shellLaw q₀ κ δ s) := by
  obtain ⟨B,hB,hm⟩ := moment_bound h hij R
  refine .of_bound (measurable_massWeight R b).aestronglyMeasurable (2 * ‖q₀‖ * ‖b‖ * B)
    ((shell_bound hS s).mono fun x hx => ?_)
  rw [massWeight,norm_mul,norm_mul,norm_norm,norm_norm]
  have := (hm 0 b x 0 0).1
  rw [Real.norm_eq_abs]
  gcongr

theorem pair_integrable (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R s k : ℕ) :
    Integrable (pairWeight i j ν R b) ((shellLaw q₀ κ δ s).prod (shellLaw q₀ κ δ k)) := by
  obtain ⟨B,hB,hm⟩ := moment_bound h hij R
  have h1 : ∀ᵐ w ∂(shellLaw q₀ κ δ s).prod (shellLaw q₀ κ δ k), ‖w.1‖ ≤ 2 * ‖q₀‖ :=
    Measure.quasiMeasurePreserving_fst.ae (shell_bound hS s)
  have h2 : ∀ᵐ w ∂(shellLaw q₀ κ δ s).prod (shellLaw q₀ κ δ k), ‖w.2‖ ≤ 2 * ‖q₀‖ :=
    Measure.quasiMeasurePreserving_snd.ae (shell_bound hS k)
  refine .of_bound (measurable_pairWeight R b).aestronglyMeasurable
    (2 * ‖q₀‖ * (2 * ‖q₀‖) * ‖b‖ * B) ?_
  filter_upwards [h1,h2] with w h1 h2
  rw [pairWeight,norm_mul,norm_mul,norm_mul,norm_norm,norm_norm,norm_norm,Real.norm_eq_abs,abs_div,
    abs_abs,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  exact mul_four (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (by positivity) h1 h2 le_rfl
    ((div_le_self (abs_nonneg _) (by norm_num)).trans (hm 0 b w.1 w.2 0).2.1)

theorem triple_integrable (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R s k l : ℕ) :
    Integrable (tripleWeight i j ν R b)
      ((shellLaw q₀ κ δ s).prod ((shellLaw q₀ κ δ k).prod (shellLaw q₀ κ δ l))) := by
  obtain ⟨B,hB,hm⟩ := moment_bound h hij R
  let P := (shellLaw q₀ κ δ s).prod ((shellLaw q₀ κ δ k).prod (shellLaw q₀ κ δ l))
  have h1 : ∀ᵐ w ∂P, ‖w.1‖ ≤ 2 * ‖q₀‖ := Measure.quasiMeasurePreserving_fst.ae (shell_bound hS s)
  have h2 : ∀ᵐ w ∂P, ‖w.2.1‖ ≤ 2 * ‖q₀‖ := (Measure.quasiMeasurePreserving_fst.comp
    Measure.quasiMeasurePreserving_snd).ae (shell_bound hS k)
  have h3 : ∀ᵐ w ∂P, ‖w.2.2‖ ≤ 2 * ‖q₀‖ := (Measure.quasiMeasurePreserving_snd.comp
    Measure.quasiMeasurePreserving_snd).ae (shell_bound hS l)
  refine .of_bound (measurable_tripleWeight R b).aestronglyMeasurable
    (2 * ‖q₀‖ * (2 * ‖q₀‖) * (2 * ‖q₀‖) * ‖b‖ * B) ?_
  filter_upwards [h1,h2,h3] with w h1 h2 h3
  rw [tripleWeight,norm_mul,norm_mul,norm_mul,norm_mul,norm_norm,norm_norm,norm_norm,norm_norm,
    Real.norm_eq_abs]
  exact mul_le_mul (mul_four (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) h1 h2 h3
    le_rfl) (hm 0 b w.1 w.2.1 w.2.2).2.2 (abs_nonneg _) (by positivity)

/-- The Cauchy inequality averaged over the first mark. -/
theorem averaged_cauchy (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hp : ∀ k, 0 ≤ p k)
    (hR : 1 ≤ R) (s : ℕ) :
    (∑ k : Fin n, p k * ∫ w, pairWeight i j ν R b w ∂(shellLaw q₀ κ δ s).prod (shellLaw q₀ κ δ k)) ^ 2 ≤
      (∫ x, massWeight i j ν R b x ∂shellLaw q₀ κ δ s) * ∑ k : Fin n, p k * ∑ l : Fin n, p l *
        ∫ w, tripleWeight i j ν R b w ∂(shellLaw q₀ κ δ s).prod
          ((shellLaw q₀ κ δ k).prod (shellLaw q₀ κ δ l)) := by
  have i1 (k : Fin n) := pair_integrable hS h hij R s k
  have i2 (k l : Fin n) := triple_integrable hS h hij R s k l
  have i3 := mass_integrable hS h hij R s
  let D (x : Space) : ℝ := ∑ k : Fin n, p k * ∫ y, pairWeight i j ν R b (x,y) ∂shellLaw q₀ κ δ k
  let C (x : Space) : ℝ := ∑ k : Fin n, p k * ∑ l : Fin n, p l *
    ∫ w, tripleWeight i j ν R b (x,w) ∂(shellLaw q₀ κ δ k).prod (shellLaw q₀ κ δ l)
  have hD : Integrable D (shellLaw q₀ κ δ s) :=
    integrable_finsetSum _ fun k _ => (i1 k).integral_prod_left.const_mul _
  have hC : Integrable C (shellLaw q₀ κ δ s) := integrable_finsetSum _ fun k _ =>
    (integrable_finsetSum _ fun l _ => (i2 k l).integral_prod_left.const_mul _).const_mul _
  have eD : ∫ x, D x ∂shellLaw q₀ κ δ s = ∑ k : Fin n, p k *
      ∫ w, pairWeight i j ν R b w ∂(shellLaw q₀ κ δ s).prod (shellLaw q₀ κ δ k) := by
    simp only [D]
    rw [integral_finsetSum _ fun k _ => (i1 k).integral_prod_left.const_mul _]
    exact Finset.sum_congr rfl fun k _ => by rw [integral_const_mul,integral_prod _ (i1 k)]
  have eC : ∫ x, C x ∂shellLaw q₀ κ δ s = ∑ k : Fin n, p k * ∑ l : Fin n, p l *
      ∫ w, tripleWeight i j ν R b w ∂(shellLaw q₀ κ δ s).prod
        ((shellLaw q₀ κ δ k).prod (shellLaw q₀ κ δ l)) := by
    have j1 (k l : Fin n) : Integrable (fun x => p l * ∫ w, tripleWeight i j ν R b (x,w)
        ∂(shellLaw q₀ κ δ k).prod (shellLaw q₀ κ δ l)) (shellLaw q₀ κ δ s) :=
      (i2 k l).integral_prod_left.const_mul _
    have j2 (k : Fin n) : Integrable (fun x => p k * ∑ l : Fin n, p l * ∫ w, tripleWeight i j ν R b (x,w)
        ∂(shellLaw q₀ κ δ k).prod (shellLaw q₀ κ δ l)) (shellLaw q₀ κ δ s) :=
      (integrable_finsetSum _ fun l _ => j1 k l).const_mul _
    simp only [C]
    rw [integral_finsetSum _ fun k _ => j2 k]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul,integral_finsetSum _ fun l _ => j1 k l]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_const_mul,integral_prod _ (i2 k l)]
  rw [← eD,← eC]
  refine split_cauchy i3 hC hD (.of_forall fun x => mul_nonneg (by positivity)
    (mass_nonneg h hij R 0 b x)) (.of_forall fun x => Finset.sum_nonneg fun k _ => mul_nonneg (hp k)
      (Finset.sum_nonneg fun l _ => mul_nonneg (hp l) (integral_nonneg fun w =>
        mul_nonneg (by positivity) (cost_nonneg h hij R 0 b _ _ _)))) (.of_forall fun x => ?_)
  have h1 := mixed_cauchy (n := n) h hij hS hp hR x
  have e1 : D x = ‖x‖ * ‖b‖ * ∑ k : Fin n, p k *
      ∫ y, ‖y‖ * (|swing i j ν R 0 b x y| / 4) ∂shellLaw q₀ κ δ k := by
    simp only [D,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e3 : ∫ y, pairWeight i j ν R b (x,y) ∂shellLaw q₀ κ δ k =
        ‖x‖ * ‖b‖ * ∫ y, ‖y‖ * (|swing i j ν R 0 b x y| / 4) ∂shellLaw q₀ κ δ k := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [pairWeight]
      ring
    rw [e3]
    ring
  have e2 : C x = ‖x‖ * ‖b‖ * ∑ k : Fin n, p k * ∑ l : Fin n, p l *
      ∫ y, ‖y‖ * ∫ z, ‖z‖ * cost i j ν R 0 b x y z ∂shellLaw q₀ κ δ l ∂shellLaw q₀ κ δ k := by
    simp only [C,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have i4 : Integrable (fun w : Space × Space => tripleWeight i j ν R b (x,w))
        ((shellLaw q₀ κ δ k).prod (shellLaw q₀ κ δ l)) := by
      obtain ⟨B,hB,hm⟩ := moment_bound h hij R
      have h1 : ∀ᵐ w ∂(shellLaw q₀ κ δ k).prod (shellLaw q₀ κ δ l), ‖w.1‖ ≤ 2 * ‖q₀‖ :=
        Measure.quasiMeasurePreserving_fst.ae (shell_bound hS k)
      have h2 : ∀ᵐ w ∂(shellLaw q₀ κ δ k).prod (shellLaw q₀ κ δ l), ‖w.2‖ ≤ 2 * ‖q₀‖ :=
        Measure.quasiMeasurePreserving_snd.ae (shell_bound hS l)
      refine .of_bound ((measurable_tripleWeight R b).comp measurable_prodMk_left).aestronglyMeasurable
        (‖x‖ * (2 * ‖q₀‖) * (2 * ‖q₀‖) * ‖b‖ * B) ?_
      filter_upwards [h1,h2] with w h1 h2
      rw [tripleWeight,norm_mul,norm_mul,norm_mul,norm_mul,norm_norm,norm_norm,norm_norm,norm_norm,
        Real.norm_eq_abs]
      exact mul_le_mul (mul_four (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        le_rfl h1 h2 le_rfl) (hm 0 b x w.1 w.2).2.2 (abs_nonneg _) (by positivity)
    have e3 : ∫ y, ∫ z, tripleWeight i j ν R b (x,y,z) ∂shellLaw q₀ κ δ l ∂shellLaw q₀ κ δ k =
        ‖x‖ * ‖b‖ * ∫ y, ‖y‖ * ∫ z, ‖z‖ * cost i j ν R 0 b x y z ∂shellLaw q₀ κ δ l ∂shellLaw q₀ κ δ k := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun z => ?_)
      simp only [tripleWeight]
      ring
    rw [integral_prod _ i4,e3]
    ring
  rw [e1,e2,massWeight,mul_pow]
  calc _ ≤ (‖x‖ * ‖b‖) ^ 2 * (mass i j ν R 0 b x * _) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
