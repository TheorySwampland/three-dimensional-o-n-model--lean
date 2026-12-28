module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Finite nets for integral operators with a bounded kernel

A kernel bounded by C has square norm at most C between two probability
spaces. Only finitely many orthonormal functions can have an image of a
given size, so the images of all functions bounded by one have a finite
net. The number of points depends only on C and on the precision.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net

open MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal

variable {W A : Type} [MeasurableSpace W] [MeasurableSpace A] {μ : Measure W} {ρ : Measure A}
  {ψ : W × A → ℝ} {C : ℝ}

/-- A measurable kernel with values in [−C, C]. -/
structure IsKernel (ψ : W × A → ℝ) (C : ℝ) : Prop where
  measurable : Measurable ψ
  bound : ∀ z, |ψ z| ≤ C

/-- Apply the kernel to a square integrable function. -/
def image (ψ : W × A → ℝ) (ρ : Measure A) (x : Lp ℝ 2 ρ) (w : W) : ℝ := ∫ a, ψ (w, a) * x a ∂ρ

/-- Mean square of the image. -/
def energy (ψ : W × A → ℝ) (μ : Measure W) (ρ : Measure A) (x : Lp ℝ 2 ρ) : ℝ :=
  ∫ w, image ψ ρ x w ^ 2 ∂μ

theorem IsKernel.nonneg [Nonempty (W × A)] (h : IsKernel ψ C) : 0 ≤ C :=
  (abs_nonneg _).trans (h.bound (Classical.arbitrary _))

section
variable [IsProbabilityMeasure ρ]

theorem IsKernel.memLp (h : IsKernel ψ C) (w : W) : MemLp (fun a => ψ (w, a)) 2 ρ :=
  MemLp.of_bound (h.measurable.comp measurable_prodMk_left).aestronglyMeasurable C
    (.of_forall fun a => h.bound (w, a))

/-- One row of the kernel as a vector. -/
def row (h : IsKernel ψ C) (ρ : Measure A) [IsProbabilityMeasure ρ] (w : W) : Lp ℝ 2 ρ :=
  (h.memLp w).toLp _

theorem image_inner (h : IsKernel ψ C) (x : Lp ℝ 2 ρ) (w : W) :
    image ψ ρ x w = ⟪row h ρ w, x⟫ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(h.memLp (ρ := ρ) w).coeFn_toLp] with a ha
  change _ = x a * (row h ρ w) a
  rw [row, ha, mul_comm]

theorem row_norm (h : IsKernel ψ C) (w : W) : ‖row h ρ w‖ ≤ C := by
  have hC : 0 ≤ C := by
    obtain ⟨a⟩ := nonempty_of_isProbabilityMeasure ρ
    exact (abs_nonneg _).trans (h.bound (w, a))
  have hs : ‖row h ρ w‖ ^ 2 ≤ C ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hi : ∫ a, ⟪(row h ρ w) a, (row h ρ w) a⟫ ∂ρ = ∫ a, ψ (w, a) ^ 2 ∂ρ := by
      refine integral_congr_ae ?_
      filter_upwards [(h.memLp (ρ := ρ) w).coeFn_toLp] with a ha
      change (row h ρ w) a * (row h ρ w) a = _
      rw [row, ha, sq]
    rw [hi]
    refine (integral_mono_of_nonneg (.of_forall fun a => sq_nonneg _)
      (integrable_const (C ^ 2)) (.of_forall fun a => sq_le_sq' ?_ ?_)).trans_eq ?_
    · exact (abs_le.mp (h.bound (w, a))).1
    · exact (abs_le.mp (h.bound (w, a))).2
    · rw [integral_const, probReal_univ, one_smul]
  exact le_of_sq_le_sq hs hC

theorem image_measurable (h : IsKernel ψ C) (x : Lp ℝ 2 ρ) : Measurable (image ψ ρ x) :=
  ((h.measurable.stronglyMeasurable.mul
    ((Lp.stronglyMeasurable x).comp_measurable measurable_snd)).integral_prod_right').measurable

theorem image_le (h : IsKernel ψ C) (x : Lp ℝ 2 ρ) (w : W) : |image ψ ρ x w| ≤ C * ‖x‖ := by
  rw [image_inner h]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (row_norm h w) (norm_nonneg _))

theorem image_add (h : IsKernel ψ C) (x y : Lp ℝ 2 ρ) (w : W) :
    image ψ ρ (x + y) w = image ψ ρ x w + image ψ ρ y w := by
  rw [image_inner h, image_inner h, image_inner h, inner_add_right]

theorem image_smul (h : IsKernel ψ C) (c : ℝ) (x : Lp ℝ 2 ρ) (w : W) :
    image ψ ρ (c • x) w = c * image ψ ρ x w := by
  rw [image_inner h, image_inner h, real_inner_smul_right]

variable [IsProbabilityMeasure μ]

theorem image_integrable (h : IsKernel ψ C) (x : Lp ℝ 2 ρ) :
    Integrable (fun w => image ψ ρ x w ^ 2) μ := by
  refine Integrable.of_bound ((image_measurable h x).pow_const 2).aestronglyMeasurable
    ((C * ‖x‖) ^ 2) (.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (image_le h x w) 2

theorem energy_le (h : IsKernel ψ C) (x : Lp ℝ 2 ρ) :
    energy ψ μ ρ x ≤ C ^ 2 * ‖x‖ ^ 2 := by
  refine (integral_mono (image_integrable h x) (integrable_const ((C * ‖x‖) ^ 2))
    fun w => ?_).trans_eq ?_
  · dsimp only
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (image_le h x w) 2
  · rw [integral_const, probReal_univ, one_smul, mul_pow]

theorem energy_add (h : IsKernel ψ C) (x y : Lp ℝ 2 ρ) :
    energy ψ μ ρ (x + y) ≤ 2 * energy ψ μ ρ x + 2 * energy ψ μ ρ y := by
  rw [energy, energy, energy, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((image_integrable h x).const_mul 2) ((image_integrable h y).const_mul 2)]
  refine integral_mono (image_integrable h _)
    (((image_integrable h x).const_mul 2).add ((image_integrable h y).const_mul 2)) fun w => ?_
  dsimp only
  rw [image_add h]
  nlinarith [sq_nonneg (image ψ ρ x w - image ψ ρ y w)]

omit [IsProbabilityMeasure μ] in
theorem energy_smul (h : IsKernel ψ C) (c : ℝ) (x : Lp ℝ 2 ρ) :
    energy ψ μ ρ (c • x) = c ^ 2 * energy ψ μ ρ x := by
  rw [energy, energy, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun w => ?_)
  dsimp only
  rw [image_smul h, mul_pow]

/-- Bessel's inequality in the variable of the image. -/
theorem energy_orthonormal (h : IsKernel ψ C) {n : ℕ} {v : Fin n → Lp ℝ 2 ρ}
    (hv : Orthonormal ℝ v) : ∑ k, energy ψ μ ρ (v k) ≤ C ^ 2 := by
  unfold energy
  rw [← integral_finsetSum _ fun k _ => image_integrable h (v k)]
  refine (integral_mono (integrable_finsetSum _ fun k _ => image_integrable h (v k))
    (integrable_const (C ^ 2)) fun w => ?_).trans_eq ?_
  · have hb := hv.sum_inner_products_le (row h ρ w) (s := Finset.univ)
    have hn := pow_le_pow_left₀ (norm_nonneg _) (row_norm (ρ := ρ) h w) 2
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) (hb.trans hn)
    rw [image_inner h, real_inner_comm, Real.norm_eq_abs, sq_abs]
  · rw [integral_const, probReal_univ, one_smul]

/-- Finitely many directions carry all images of size ε. -/
theorem exists_directions (h : IsKernel ψ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ≤ ⌊C ^ 2 / ε⌋₊, ∃ v : Fin n → Lp ℝ 2 ρ, Orthonormal ℝ v ∧
      ∀ x : Lp ℝ 2 ρ, (∀ k, ⟪v k, x⟫ = 0) → energy ψ μ ρ x ≤ ε * ‖x‖ ^ 2 := by
  classical
  let P (n : ℕ) : Prop := ∃ v : Fin n → Lp ℝ 2 ρ, Orthonormal ℝ v ∧ ∀ k, ε ≤ energy ψ μ ρ (v k)
  have hb (n : ℕ) (hn : P n) : n ≤ ⌊C ^ 2 / ε⌋₊ := by
    obtain ⟨v, hv, he⟩ := hn
    refine Nat.le_floor ((le_div_iff₀ hε).mpr ?_)
    refine le_trans ?_ (energy_orthonormal (μ := μ) h hv)
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun k _ => he k)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h₀ : P 0 := ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
  let n := Nat.findGreatest P ⌊C ^ 2 / ε⌋₊
  have hn : P n := Nat.findGreatest_spec (Nat.zero_le _) h₀
  obtain ⟨v, hv, he⟩ := hn
  refine ⟨n, Nat.findGreatest_le _, v, hv, fun x hx => ?_⟩
  by_cases hz : x = 0
  · subst hz
    have := energy_le (μ := μ) h (0 : Lp ℝ 2 ρ)
    simpa using this
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hz
  by_contra! hlt
  let e := ‖x‖⁻¹ • x
  have hee : energy ψ μ ρ e = ‖x‖⁻¹ ^ 2 * energy ψ μ ρ x := energy_smul h _ _
  have hle : ε ≤ energy ψ μ ρ e := by
    rw [hee, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hlt.le
  have hnew : P (n + 1) := by
    refine ⟨Fin.cons e v, ?_, Fin.cases hle he⟩
    have hone : ‖e‖ = 1 := by
      simp only [e, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ hp.ne'
    have hev (k : Fin n) : ⟪v k, e⟫ = 0 := by
      simp only [e, real_inner_smul_right, hx, mul_zero]
    have hall : ∀ i, ‖(Fin.cons e v : Fin (n + 1) → Lp ℝ 2 ρ) i‖ = 1 := Fin.cases hone hv.1
    refine ⟨hall, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · exact fun hij => (hij rfl).elim
      · intro _
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [real_inner_comm, hev]
      · intro _
        simp only [Fin.cons_zero, Fin.cons_succ, hev]
      · intro hij
        simp only [Fin.cons_succ]
        exact hv.2 fun h => hij (congrArg Fin.succ h)
  have := Nat.le_findGreatest (hb _ hnew) hnew
  exact Nat.not_succ_le_self _ this

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net
end
