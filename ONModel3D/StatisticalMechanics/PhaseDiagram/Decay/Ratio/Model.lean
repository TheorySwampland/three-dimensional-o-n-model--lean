module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Linear
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ChargeAxis

/-! Formal combinations of the steps `X_a, …, X_{a+n-1}` with the regularized
defect, non-gaussianity/summable/triangle.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio

open Finset MeasureTheory
open Duration (Window window windowed two)
open QuantumFieldTheory.SpinField
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection (complex_nonneg)

variable {N : ℕ+} (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))

/-- The combination of the steps after `a` with the first `n` coefficients. -/
def combine (a n : ℕ) : (ℕ → ℝ) →ₗ[ℝ] Window :=
  ∑ t ∈ range n, (LinearMap.proj t : (ℕ → ℝ) →ₗ[ℝ] ℝ).smulRight (step (a + t))

theorem combine_apply (a n : ℕ) (c : ℕ → ℝ) :
    combine a n c = ∑ t ∈ range n, c t • step (a + t) := by
  simp [combine]

/-- The square sum of the first `n` coefficients. -/
def diagonal (n : ℕ) : LinearMap.BilinForm ℝ (ℕ → ℝ) :=
  LinearMap.mk₂ ℝ (fun c d => ∑ t ∈ range n, c t * d t)
    (fun c d e => by simp [add_mul, sum_add_distrib])
    (fun r c d => by simp [mul_sum, mul_assoc])
    (fun c d e => by simp [mul_add, sum_add_distrib])
    (fun r c d => by simp [mul_sum, mul_left_comm])

theorem diagonal_apply (n : ℕ) (c d : ℕ → ℝ) :
    diagonal n c d = ∑ t ∈ range n, c t * d t := rfl

/-- The regularized defect on formal combinations. -/
def regular (p : Window) (a n : ℕ) (ε : ℝ) : LinearMap.BilinForm ℝ (ℕ → ℝ) :=
  (defectForm i j ν p).compl₁₂ (combine a n) (combine a n) + ε • diagonal n

theorem regular_apply (p : Window) (a n : ℕ) (ε : ℝ) (c d : ℕ → ℝ) :
    regular i j ν p a n ε c d =
      defect i j ν p (combine a n c) (combine a n d) + ε * ∑ t ∈ range n, c t * d t := rfl

/-- The formal basis. -/
def basis (t : ℕ) : ℕ → ℝ := Pi.single t 1

theorem basis_apply (t l : ℕ) : basis t l = if l = t then 1 else 0 := by
  simp [basis, Pi.single_apply]

theorem combine_basis (a : ℕ) {n t : ℕ} (ht : t < n) : combine a n (basis t) = step (a + t) := by
  rw [combine_apply, sum_eq_single t]
  · simp [basis_apply]
  · intro l _ hl
    simp [basis_apply, hl]
  · intro h; exact absurd (mem_range.mpr ht) h

theorem span_zero {s : Set ℕ} {x : ℕ → ℝ} (hx : x ∈ Submodule.span ℝ (basis '' s)) {l : ℕ}
    (hl : l ∉ s) : x l = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨t, ht, rfl⟩ := hy
    rw [basis_apply]
    refine ite_eq_right ?_
    rintro rfl
    exact hl ht
  | zero => rfl
  | add y z _ _ hy hz => simp [hy, hz]
  | smul c y _ hy => simp [hy]

theorem combine_sum (a n : ℕ) :
    combine a n (∑ t ∈ range n, basis t) = wave (a + n) - wave a := by
  rw [map_sum, sum_congr rfl fun t ht => combine_basis a (mem_range.mp ht)]
  have := sum_range_sub (fun t => wave (a + t)) n
  simpa [step, add_assoc] using this

/-- Only the first `k + 1` coefficients of a past combination count. -/
theorem combine_past (a : ℕ) {n k : ℕ} (hk : k < n) {x : ℕ → ℝ}
    (hx : x ∈ Submodule.span ℝ (basis '' Set.Iic k)) :
    combine a n x = ∑ t ∈ range (k + 1), x t • step (a + t) := by
  rw [combine_apply]
  symm
  refine sum_subset (range_subset_range.mpr hk) fun t _ ht => ?_
  rw [span_zero hx (l := t) (by simpa [Nat.lt_succ_iff] using ht), zero_smul]

theorem box_mono {r s : ℕ} (h : r ≤ s) : box r ⊆ box s := by
  intro x hx
  simp only [box, Fintype.mem_piFinset, mem_Icc] at hx ⊢
  intro k
  have := hx k
  omega

theorem support_past (hs : ∀ l, (step l).support ⊆ box (2 ^ (l + 3))) (a : ℕ) {n k : ℕ}
    (hk : k < n) {x : ℕ → ℝ} (hx : x ∈ Submodule.span ℝ (basis '' Set.Iic k)) :
    (combine a n x).support ⊆ box (2 ^ (a + k + 3)) := by
  classical
  rw [combine_past a hk hx]
  refine Finsupp.support_finsetSum.trans (biUnion_subset.mpr fun t ht => ?_)
  refine Finsupp.support_smul.trans ((hs _).trans (box_mono ?_))
  exact Nat.pow_le_pow_right (by norm_num) (by have := mem_range.mp ht; omega)

variable {i j ν}

theorem window_local (w : Window) {A : Set Site} (hA : (w.support : Set Site) ⊆ A)
    {σ τ : SpinConfiguration N} (h : Set.EqOn σ τ A) : window i j w σ = window i j w τ :=
  Finset.sum_congr rfl fun x hx => by
    change _ * coord i j (σ x) = _ * coord i j (τ x)
    rw [h (hA hx)]

/-- The leg at one window turns with the plane. -/
theorem window_rotate (h : i ≠ j) (s : ℝ) (w : Window) (σ : SpinConfiguration N) :
    window i j w (Critical.rotate (Critical.planeRotation h s) σ) =
      Complex.exp (↑(-s) * Complex.I) * window i j w σ := by
  rw [window, window, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun x _ => ?_
  have he : coord i j (Critical.rotate (Critical.planeRotation h s) σ x) =
      Complex.exp (↑(-s) * Complex.I) * coord i j (σ x) :=
    Critical.AngularCharge.coord_rotation h s (σ x)
  rw [he]
  ring

/-- Two equal positive legs and a negative one are local and carry one unit of charge. -/
theorem triple_local (p d : Window) {r : ℕ} (hp : p.support ⊆ box r) (hd : d.support ⊆ box r) :
    IsLocal i j (fun σ => window i j p σ ^ 2 * (starRingEnd ℂ) (window i j d σ)) r where
  continuous := ((continuous_window i j p).pow 2).mul
    (Complex.continuous_conj.comp (continuous_window i j d))
  locality σ τ h := by
    simp only [window_local p (by exact_mod_cast hp) h, window_local d (by exact_mod_cast hd) h]
  charge h s σ := by
    simp only [window_rotate h, map_mul]
    have he : Complex.exp (↑(-s) * Complex.I) *
        (starRingEnd ℂ) (Complex.exp (↑(-s) * Complex.I)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
      norm_num
    linear_combination (Complex.exp (↑(-s) * Complex.I) * window i j p σ ^ 2 *
      (starRingEnd ℂ) (window i j d σ)) * he

theorem word_local (p d : Window) {r : ℕ} (hp : p.support ⊆ box r) (hd : d.support ⊆ box r) :
    IsLocal i j (word i j ν p d) r where
  continuous := continuous_word i j ν p d
  locality σ τ h := by
    rw [word, word, window_local p (by exact_mod_cast hp) h,
      window_local d (by exact_mod_cast hd) h]
  charge h s σ := by
    have h1 := (triple_local (i := i) (j := j) p d hp hd).charge h s σ
    rw [word, word, h1, window_rotate h]
    ring

/-- The reflected squares are nonnegative in planes outside the supports. -/
theorem sixfold_nonneg (hr : IsReflectionPositiveState ν.toMeasure) {U : SpinConfiguration N → ℂ}
    {r D : ℕ} (hU : IsLocal i j U r) (hD : r ≤ D) : 0 ≤ sixfold ν U D := by
  have hb (k : Fin 3) (x : Site) (hx : x ∈ box r) : -(D:ℤ) ≤ x k ∧ x k ≤ D := by
    simp only [box, Fintype.mem_piFinset, mem_Icc] at hx
    have := hx k
    omega
  refine mul_nonneg (Nat.cast_nonneg D) (sum_nonneg fun k _ => add_nonneg ?_ ?_)
  · exact complex_nonneg hr (.axis k) (box r).finite_toSet (.inl fun x hx => show (Normal.axis k).ht x ≤ 2 * D by
        simpa [Normal.ht] using (hb k x hx).2)
      hU.continuous hU.locality
  · exact complex_nonneg hr (.axis k) (box r).finite_toSet (.inr fun x hx => show -(2 * (D:ℤ)) ≤ (Normal.axis k).ht x by
        have := (hb k x hx).1
        change -(2 * (D:ℤ)) ≤ 2 * x k
        omega)
      hU.continuous hU.locality

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio
end
