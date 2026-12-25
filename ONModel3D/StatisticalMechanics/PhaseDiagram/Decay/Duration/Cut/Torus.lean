module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut.Bound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Limit

/-! The alternating cut bound for periodic states, summable/duration.md (3). A torus is a
ferromagnetic graph, and finite windows are pushed forward to it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut

open MeasureTheory
open scoped NNReal ComplexConjugate
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.Critical.Charge
open MvPolynomial (X)

variable {N : ℕ+} {i j : Fin N} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]

/-- The part of the second moment at `x` without trace, against `k` arms. -/
def excess (i j m : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (W : Window) (k : ℕ)
    (x : Site) : ℝ :=
  ∫ σ, (spread i j (Multiset.replicate k (unit 0)) (Multiset.replicate k W) σ).re *
    (‖coord i j (σ x)‖ ^ 2 / 2 - (σ x).val m ^ 2) ∂ν.toMeasure

/-- The table of `k` arms with `l` double labels of each sign. -/
def crossed (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (W a : Window) (k l : ℕ) :
    ℝ :=
  ∫ σ, (spread i j (Multiset.replicate k (unit 0)) (Multiset.replicate k W) σ).re *
    ‖a.sum fun x t => (t : ℂ) * coord i j (σ x) ^ 2‖ ^ (2 * l) ∂ν.toMeasure

/-- The mass of `k` arms. -/
def mass (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (W : Window) (k : ℕ) : ℝ :=
  windowed i j ν (Multiset.replicate k (unit 0)) (Multiset.replicate k W)

theorem continuous_site (i : Fin N) (x : Site) :
    Continuous fun σ : SpinConfiguration N => (σ x).val i :=
  (EuclideanSpace.proj i).continuous.comp (continuous_subtypeVal.comp (continuous_apply x))

theorem continuous_excess (i j m : Fin N) (W : Window) (k : ℕ) (x : Site) :
    Continuous fun σ : SpinConfiguration N =>
      (spread i j (Multiset.replicate k (unit 0)) (Multiset.replicate k W) σ).re *
        (‖coord i j (σ x)‖ ^ 2 / 2 - (σ x).val m ^ 2) :=
  (Complex.continuous_re.comp (continuous_spread i j _ _)).mul
    (((((continuous_coord i j).comp (continuous_apply x)).norm.pow 2).div_const 2).sub
      ((continuous_site m x).pow 2))

theorem continuous_crossed (i j : Fin N) (W a : Window) (k l : ℕ) :
    Continuous fun σ : SpinConfiguration N =>
      (spread i j (Multiset.replicate k (unit 0)) (Multiset.replicate k W) σ).re *
        ‖a.sum fun x t => (t : ℂ) * coord i j (σ x) ^ 2‖ ^ (2 * l) :=
  (Complex.continuous_re.comp (continuous_spread i j _ _)).mul
    ((continuous_finsetSum _ fun x _ => continuous_const.mul
      (((continuous_coord i j).comp (continuous_apply x)).pow 2)).norm.pow _)

theorem re_mul_real {ν : ProbabilityMeasure (SpinConfiguration N)} {c : SpinConfiguration N → ℂ}
    {r : SpinConfiguration N → ℝ} (hc : Continuous c) (hr : Continuous r) :
    (∫ σ, c σ * (r σ : ℂ) ∂ν.toMeasure).re = ∫ σ, (c σ).re * r σ ∂ν.toMeasure := by
  have h := integral_re ((hc.mul (Complex.continuous_ofReal.comp hr)).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _))
  refine h.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_))
  exact Complex.re_mul_ofReal _ _

theorem arm_eq (ν : ProbabilityMeasure (SpinConfiguration N)) (W : Window) (k : ℕ) :
    arm i j ν W k = mass i j ν W k / k.factorial := by
  rw [arm, row, Multiset.replicate_zero, zero_add, Nat.sub_zero]
  rfl

theorem stay_eq (m : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (W : Window) (k : ℕ)
    (x : Site) : stay i j m ν W k x = 2 * excess i j m ν W k x / (k * mass i j ν W k) := by
  have hr : Continuous fun σ : SpinConfiguration N =>
      ‖coord i j (σ x)‖ ^ 2 / 2 - (σ x).val m ^ 2 :=
    ((((continuous_coord i j).comp (continuous_apply x)).norm.pow 2).div_const 2).sub
      ((continuous_site m x).pow 2)
  have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [stay, re_mul_real (continuous_spread i j _ _) hr, arm_eq, mul_assoc (k : ℝ),
    mul_div_cancel₀ _ hf]
  rfl

/-- The torus as a ferromagnetic graph. -/
def torusGraph {β : ℝ} (hβ : 0 ≤ β) (p : Site →+ T) : Bridge.Graph T (T × Fin 3) where
  left e := e.1
  right := torusTarget p
  coupling _ := β
  nonneg _ := hβ

omit [DecidableEq T] in
theorem torus_energy {β : ℝ} (hβ : 0 ≤ β) (p : Site →+ T) (η : PeriodicConfig N T) :
    Real.exp (spinEnergy (torusGraph hβ p) η) = torusWeight β p η := by
  rw [torusWeight, torusEnergy, spinEnergy, Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  rfl

omit [DecidableEq T] in
theorem torus_integral {β : ℝ} (hβ : 0 ≤ β) (p : Site →+ T) {F : SpinConfiguration N → ℝ}
    (hF : Continuous F) : ∫ σ, F σ ∂(torusState N β p).toMeasure =
      (∫ η, F (extendPeriod p η) * Real.exp (spinEnergy (torusGraph hβ p) η) ∂spinProduct N T) /
        torusPartition N β p := by
  rw [torusState, integral_periodLaw p _ hF, integral_torusLaw]
  simp only [torus_energy]

theorem push_sum {M : Type*} [AddCommGroup M] [Module ℝ M] (p : Site →+ T) (a : Window)
    (G : T → M) : ∑ t, push p a t • G t = a.sum fun x s => s • G (p x) := by
  simp only [push, Finsupp.sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single_of_mem (p x) (Finset.mem_univ _) fun t _ ht => by
    rw [ite_eq_right ht.symm, zero_smul], ite_eq_left rfl]

/-- The pushed window with nonnegative weights. -/
def lift (p : Site →+ T) (W : Window) (t : T) : ℝ≥0 := (push p W t).toNNReal

omit [Fintype T] in
theorem lift_coe (p : Site →+ T) {W : Window} (hW : 0 ≤ W) (t : T) :
    (lift p W t : ℝ) = push p W t := Real.coe_toNNReal _ (push_nonneg p hW t)

theorem planar_arms (p : Site →+ T) {W : Window} (hW : 0 ≤ W) (k : ℕ) (η : PeriodicConfig N T) :
    planar (fun t => coord i j (η t)) (arms (lift p W) (p 0) k) =
      spread i j (Multiset.replicate k (unit 0)) (Multiset.replicate k W) (extendPeriod p η) := by
  have ho : planar (fun t => coord i j (η t)) (outer (lift p W)) =
      conj (window i j W (extendPeriod p η)) := by
    rw [← value_push, Product.value, map_sum, outer, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, map_mul, Complex.conj_ofReal, ← lift_coe p hW]
    simp only [planar, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X,
      Sum.elim_inr]
    rfl
  rw [arms, map_mul, map_pow, map_pow, ho, spread, Multiset.map_replicate, Multiset.map_replicate,
    Multiset.prod_replicate, Multiset.prod_replicate, window_unit]
  simp only [planar, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Sum.elim_inl]
  rfl

theorem planar_double (p : Site →+ T) {a : Window} (ha : 0 ≤ a) (η : PeriodicConfig N T) :
    planar (fun t => coord i j (η t)) (plus (lift p a)) =
      a.sum (fun x t => (t : ℂ) * coord i j (extendPeriod p η x) ^ 2) ∧
    planar (fun t => coord i j (η t)) (minus (lift p a)) =
      conj (a.sum fun x t => (t : ℂ) * coord i j (extendPeriod p η x) ^ 2) := by
  have hs := push_sum p a fun t => coord i j (η t) ^ 2
  simp only [Complex.real_smul] at hs
  change _ = a.sum fun x t => (t : ℂ) * coord i j (extendPeriod p η x) ^ 2 at hs
  rw [← hs, map_sum, plus, minus, map_sum, map_sum]
  constructor <;> refine Finset.sum_congr rfl fun t _ => ?_
  · rw [← lift_coe p ha, map_mul, map_mul, sq]
    simp only [planar, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X,
      Sum.elim_inl]
    rfl
  · rw [← lift_coe p ha, map_mul, map_mul, map_mul, Complex.conj_ofReal, sq, map_mul]
    simp only [planar, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X,
      Sum.elim_inr]
    rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut
end
