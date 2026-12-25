module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Energy
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Side
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Integral.Pi

/-! The kernel of a seam as a mixture of products, plateau/seamfield.md (1). A record
consists of independent standard Gaussian variables for the outer coordinates and of
independent Poisson numbers of positive and negative labels at every site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam

open MeasureTheory ProbabilityTheory Product
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate InnerProductSpace NNReal

variable {I : Type*} [Fintype I] {N : ℕ+} {i j : Fin N} {b : I → ℝ≥0}

/-- The Gaussian variables and the numbers of labels at the sites of a seam. -/
abbrev Record (I : Type*) (N : ℕ+) := (I × Fin N → ℝ) × (I × Bool → ℕ)

/-- The law of the records. -/
def law (N : ℕ+) (b : I → ℝ≥0) : Measure (Record I N) :=
  (Measure.pi fun _ => gaussianReal 0 1).prod (Measure.pi fun p => poissonMeasure (b p.1 / 2))

instance : IsProbabilityMeasure (law N b) := by unfold law; infer_instance

theorem integral_power (r : ℝ≥0) (w : ℂ) :
    ∫ n, w ^ n ∂poissonMeasure r = Complex.exp (r * (w - 1)) := by
  rw [integral_poissonMeasure, mul_sub, mul_one, sub_eq_neg_add, Complex.exp_add,
    Complex.exp_eq_exp_ℂ, ← (NormedSpace.expSeries_div_hasSum_exp ((r : ℂ) * w)).tsum_eq,
    ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [Complex.real_smul, ← Complex.exp_eq_exp_ℂ]
  push_cast
  ring

theorem integral_gauss (t : ℝ) : ∫ x, Real.exp (t * x) ∂gaussianReal 0 1 = Real.exp (t ^ 2 / 2) := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
  simpa [mgf] using h

/-- The letter of a label. -/
def tone (i j : Fin N) (σ : I → Spin N) (p : I × Bool) : ℂ :=
  if p.2 then conj (coord i j (σ p.1)) else coord i j (σ p.1)

/-- The labels of a record of one sign. -/
def load (m : I × Bool → ℕ) (s : Bool) : Multiset I := ∑ x, Multiset.replicate (m (x, s)) x

theorem labels_load [DecidableEq I] (m : I × Bool → ℕ) (σ : I → Spin N) :
    labels i j (points (load m false)) (points (load m true)) σ = ∏ p, tone i j σ p ^ m p := by
  have hv (x : I) : value i j (Pi.single x 1) σ = coord i j (σ x) := by
    rw [value, Finset.sum_eq_single_of_mem x (Finset.mem_univ x) fun y _ hy => by
      rw [Pi.single_eq_of_ne hy, Complex.ofReal_zero, zero_mul], Pi.single_eq_same,
      Complex.ofReal_one, one_mul]
  have hs (s : Bool) (F : (I → ℝ) → ℂ) : ((points (load m s)).map F).prod =
      ∏ x, F (Pi.single x 1) ^ m (x, s) := by
    rw [load]
    induction (Finset.univ : Finset I) using Finset.induction_on with
    | empty => simp [points]
    | insert x S hx ih =>
      rw [Finset.sum_insert hx, Finset.prod_insert hx, ← ih]
      simp only [points, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
        Multiset.prod_replicate]
  rw [labels, hs, hs, Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, hv, tone, Bool.false_eq_true, ite_true, ite_false,
    Finset.prod_mul_distrib]
  ring

/-- The factor of one side for a record. -/
def factor (i j : Fin N) (b : I → ℝ≥0) (q : Record I N) (σ : I → Spin N) : ℂ :=
  (∏ p, tone i j σ p ^ q.2 p) * (Real.exp (tail i j (fun x => b x) q.1 σ) : ℂ)

theorem inner_tone (hij : i ≠ j) (s t : Spin N) : ⟪s.val, t.val⟫_ℝ =
    (coord i j s * conj (coord i j t)).re + ∑ l, if Outer i j l then s.val l * t.val l else 0 := by
  have h1 : ⟪s.val, t.val⟫_ℝ = ∑ l, s.val l * t.val l := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  have h2 : (coord i j s * conj (coord i j t)).re = s.val i * t.val i + s.val j * t.val j := by
    simp [coord]
  rw [h1, h2, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _
    (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), ← Finset.sum_filter, add_assoc]
  congr 2
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext l
  rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_erase, and_iff_left (Finset.mem_univ l),
    and_iff_right (Finset.mem_univ l), and_comm]
  rfl

theorem integral_tail (σ τ : I → Spin N) :
    ∫ ξ, Real.exp (tail i j (fun x => b x) ξ σ) * Real.exp (tail i j (fun x => b x) ξ τ)
      ∂(Measure.pi fun _ : I × Fin N => gaussianReal 0 1) =
      Real.exp (∑ x, ∑ l, if Outer i j l then b x * ((σ x).val l * (τ x).val l) else 0) := by
  let t (p : I × Fin N) : ℝ :=
    if Outer i j p.2 then √(b p.1) * ((σ p.1).val p.2 + (τ p.1).val p.2) else 0
  let c (p : I × Fin N) : ℝ :=
    if Outer i j p.2 then b p.1 / 2 * ((σ p.1).val p.2 ^ 2 + (τ p.1).val p.2 ^ 2) else 0
  have he (ξ : I × Fin N → ℝ) : Real.exp (tail i j (fun x => b x) ξ σ) *
      Real.exp (tail i j (fun x => b x) ξ τ) = ∏ p, Real.exp (-c p) * Real.exp (t p * ξ p) := by
    simp only [← Real.exp_add]
    rw [← Real.exp_sum, Fintype.sum_prod_type, tail, tail, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [field, penalty, t, c]
    split_ifs <;> ring
  simp only [he]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun p x => Real.exp (-c p) * Real.exp (t p * x))]
  simp only [integral_const_mul, integral_gauss]
  simp only [← Real.exp_add]
  rw [← Real.exp_sum, Fintype.sum_prod_type]
  refine congrArg _ (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun l _ => ?_)
  simp only [t, c]
  split_ifs
  · rw [mul_pow, Real.sq_sqrt (b x).coe_nonneg]
    ring
  · ring

/-- The kernel of the seam, plateau/seamfield.md (1). -/
theorem integral_factor (hij : i ≠ j) (σ τ : I → Spin N) :
    ∫ q, factor i j b q σ * conj (factor i j b q τ) ∂law N b =
      (Real.exp (∑ x, b x * (⟪(σ x).val, (τ x).val⟫_ℝ - 1)) : ℂ) := by
  have he (q : Record I N) : factor i j b q σ * conj (factor i j b q τ) =
      ((Real.exp (tail i j (fun x => b x) q.1 σ) * Real.exp (tail i j (fun x => b x) q.1 τ) : ℝ) : ℂ) *
        ∏ p, (tone i j σ p * conj (tone i j τ p)) ^ q.2 p := by
    simp only [factor, map_mul, map_prod, map_pow, Complex.conj_ofReal, mul_pow,
      Finset.prod_mul_distrib, Complex.ofReal_mul]
    ring
  simp only [he]
  rw [law, integral_prod_mul (fun ξ : I × Fin N → ℝ => ((Real.exp (tail i j (fun x => b x) ξ σ) *
      Real.exp (tail i j (fun x => b x) ξ τ) : ℝ) : ℂ)) fun m : I × Bool → ℕ =>
        ∏ p, (tone i j σ p * conj (tone i j τ p)) ^ m p, integral_complex_ofReal, integral_tail,
    integral_fintype_prod_eq_prod (𝕜 := ℂ) fun p n => (tone i j σ p * conj (tone i j τ p)) ^ n]
  simp only [integral_power]
  rw [← Complex.exp_sum, Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_exp]
  congr 1
  rw [Fintype.sum_prod_type, Complex.ofReal_sum, ← Finset.sum_add_distrib, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 (z w : ℂ) : ((z * conj w).re : ℂ) = (z * conj w + conj z * w) / 2 := by
    rw [Complex.re_eq_add_conj, map_mul, Complex.conj_conj]
  rw [inner_tone hij, Fintype.sum_bool]
  simp only [tone, Bool.false_eq_true, ite_true, ite_false, Complex.conj_conj]
  have h2 : (∑ l, if Outer i j l then (b x : ℝ) * ((σ x).val l * (τ x).val l) else 0) =
      b x * ∑ l, if Outer i j l then (σ x).val l * (τ x).val l else 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by split_ifs <;> ring
  rw [h2]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, h1]
  push_cast
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam
end
