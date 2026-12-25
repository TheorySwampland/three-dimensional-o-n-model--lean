module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ChargeAxis

/-! Symmetries of the tables of labels, large-charge/labelexchange.md: exchange of
the two signs, translations, signed coordinate permutations, internal rotations
and continuity in the state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth

open MeasureTheory
open QuantumFieldTheory.SpinField
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)
open QuantumFieldTheory.SpinField.Critical.AngularCharge (coord_rotation)
open QFTInfra.LatticeMaximalCorrelation (signedPermutation IsReflectionPositiveState)
open Chain (continuous_labels table_eq)
open scoped ComplexConjugate

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {P M : Multiset Site}

/-- Reflection positivity, internal symmetry and positive moments of a boundary state. -/
theorem reflected (h : Threshold.BoundaryState β ν) :
    IsReflectionPositiveState ν.toMeasure ∧ Critical.IsSpinSymmetric ν ∧
      Critical.HasPositiveSpinMoments ν :=
  Threshold.signed_input h.pos h.zero h.stationary h.gibbs

theorem integral_preserving {T : SpinConfiguration N → SpinConfiguration N} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hT : MeasurePreserving T ν.toMeasure ν.toMeasure) {F : SpinConfiguration N → E}
    (hF : Continuous F) : (∫ σ, F (T σ) ∂ν.toMeasure) = ∫ σ, F σ ∂ν.toMeasure := by
  rw [← integral_map hT.aemeasurable (hF.aestronglyMeasurable), hT.map_eq]

theorem continuous_site (i j : Fin N) (x : Site) :
    Continuous fun σ : SpinConfiguration N => coord i j (σ x) :=
  (continuous_coord i j).comp (continuous_apply x)

theorem norm_coord_le (hij : i ≠ j) (s : Spin N) : ‖coord i j s‖ ≤ 1 := by
  have h := Critical.Charge.norm_coord_sq hij s
  refine (sq_le_one_iff₀ (norm_nonneg _)).mp (h.trans_le ?_)
  exact sub_le_self 1 (sq_nonneg _)

private theorem norm_prod_le {f : Site → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (P : Multiset Site) :
    ‖(P.map f).prod‖ ≤ 1 := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons a P h =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact (mul_le_mul (hf a) h (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem norm_labels_le (hij : i ≠ j) (P M : Multiset Site) (σ : SpinConfiguration N) :
    ‖labels i j P M σ‖ ≤ 1 := by
  rw [labels, norm_mul]
  exact (mul_le_mul (norm_prod_le (fun x => norm_coord_le hij (σ x)) P)
    (norm_prod_le (fun x => (RCLike.norm_conj _).trans_le (norm_coord_le hij (σ x))) M)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem conj_labels (i j : Fin N) (P M : Multiset Site) (σ : SpinConfiguration N) :
    conj (labels i j P M σ) = labels i j M P σ := by
  simp only [labels, map_mul, map_multiset_prod, Multiset.map_map, Function.comp_def,
    Complex.conj_conj]
  exact mul_comm _ _

/-- Tables are continuous under weak convergence of the states. -/
theorem continuous_table (i j : Fin N) (P M : Multiset Site) :
    Continuous fun ν : ProbabilityMeasure (SpinConfiguration N) => table i j ν P M :=
  continuous_iff_continuousAt.mpr fun _ => Chain.tendsto_table Filter.tendsto_id i j P M

@[simp] theorem table_zero (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) :
    table i j ν 0 0 = 1 := by
  simp [table, labels]

theorem table_flip (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (P M : Multiset Site) : table i j ν P M = table i j ν M P := by
  simp only [table_eq, ← conj_labels i j M P, Complex.conj_re]

theorem abs_table_le_one (hij : i ≠ j) (ν : ProbabilityMeasure (SpinConfiguration N))
    (P M : Multiset Site) : |table i j ν P M| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans
    ((norm_integral_le_of_norm_le_const (C := 1) ?_).trans_eq (by simp))
  exact Filter.Eventually.of_forall (norm_labels_le hij P M)

theorem table_le_one (hij : i ≠ j) (ν : ProbabilityMeasure (SpinConfiguration N))
    (P M : Multiset Site) : table i j ν P M ≤ 1 :=
  (le_abs_self _).trans (abs_table_le_one hij ν P M)

private theorem table_map {f : Site → Site}
    (hf : MeasurePreserving (fun σ : SpinConfiguration N => σ ∘ f) ν.toMeasure ν.toMeasure)
    (P M : Multiset Site) : table i j ν (P.map f) (M.map f) = table i j ν P M := by
  have h := integral_preserving hf (continuous_labels i j P M)
  simp only [table, ← h]
  simp only [labels, Multiset.map_map, Function.comp_def]

/-- Translation of all sites. -/
theorem table_translate (h : IsTranslationInvariant ν) (P M : Multiset Site) (v : Site) :
    table i j ν (P.map (· + v)) (M.map (· + v)) = table i j ν P M := by
  simp only [add_comm _ v]
  exact table_map (h v) P M

theorem triple_translate (h : IsTranslationInvariant ν) (x u v : Site) :
    triple i j ν x u v = triple i j ν 0 (u - x) (v - x) := by
  have he := table_translate (i := i) (j := j) h {0, 0} {u - x, v - x} x
  simpa [triple] using he

/-- Signed permutations of the lattice coordinates. -/
theorem table_symm (h : Threshold.BoundaryState β ν) (π : Equiv.Perm (Fin 3)) {ε : Fin 3 → ℤ}
    (hε : ∀ k, ε k = 1 ∨ ε k = -1) (P M : Multiset Site) :
    table i j ν (P.map (signedPermutation π ε)) (M.map (signedPermutation π ε)) =
      table i j ν P M :=
  table_map ((reflected h).1.cubic π ε hε) P M

private theorem labels_rotation (hij : i ≠ j) (s : ℝ) (P M : Multiset Site)
    (σ : SpinConfiguration N) :
    labels i j P M (Critical.rotate (Critical.planeRotation hij s) σ) =
      Complex.exp (↑(-s) * Complex.I) ^ P.card * conj (Complex.exp (↑(-s) * Complex.I)) ^ M.card *
        labels i j P M σ := by
  have he (x : Site) : coord i j (Critical.rotate (Critical.planeRotation hij s) σ x) =
      Complex.exp (↑(-s) * Complex.I) * coord i j (σ x) := coord_rotation hij s (σ x)
  simp only [labels, he, map_mul, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
  ring

/-- A table with different numbers of positive and negative labels vanishes. -/
theorem table_neutral (h : IsIsotropic ν) (hij : i ≠ j) (hc : P.card ≠ M.card) :
    table i j ν P M = 0 := by
  have hd : (P.card : ℝ) - M.card ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hc)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s * ((P.card : ℝ) - M.card) = Real.pi := ⟨_, div_mul_cancel₀ _ hd⟩
  have hr := integral_preserving
    (Critical.spinSymmetric_of_isotropic h (Critical.planeRotation hij s))
    (continuous_labels i j P M)
  have he : Complex.exp (↑(-s) * Complex.I) ^ P.card *
      conj (Complex.exp (↑(-s) * Complex.I)) ^ M.card = -1 := by
    have hs : (s : ℂ) * ((P.card : ℂ) - M.card) = Real.pi := by
      simpa only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast] using
        congrArg Complex.ofReal hs
    rw [← Complex.exp_conj, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add,
      ← Complex.exp_neg_pi_mul_I]
    congr 1
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
    linear_combination -Complex.I * hs
  simp only [labels_rotation, he, neg_one_mul, integral_neg] at hr
  have hz : (∫ σ, labels i j P M σ ∂ν.toMeasure) = 0 := by linear_combination -hr / 2
  rw [table, hz, Complex.zero_re]

theorem table_replicate (h : IsTranslationInvariant ν) (k : ℕ) (x y : Site) :
    table i j ν (.replicate k x) (.replicate k y) = charge i j k ν (y - x) := by
  have he := table_translate (i := i) (j := j) h (.replicate k 0) (.replicate k (y - x)) x
  rw [Multiset.map_replicate, Multiset.map_replicate, zero_add, sub_add_cancel] at he
  rw [he]
  simp [table, labels, charge]

theorem table_pair (h : IsTranslationInvariant ν) (x y : Site) :
    table i j ν {x} {y} = charge i j 1 ν (y - x) := by
  simpa using table_replicate (i := i) (j := j) h 1 x y

theorem table_double (h : IsTranslationInvariant ν) (x y : Site) :
    table i j ν {x, x} {y, y} = charge i j 2 ν (y - x) := by
  simpa [Multiset.replicate_succ] using table_replicate (i := i) (j := j) h 2 x y

theorem charge_neg (h : IsTranslationInvariant ν) (k : ℕ) (x : Site) :
    charge i j k ν (-x) = charge i j k ν x := by
  rw [← zero_sub, ← table_replicate h, table_flip, table_replicate h, sub_zero]

theorem abs_charge_le_one (hij : i ≠ j) (h : IsTranslationInvariant ν) (k : ℕ) (x : Site) :
    |charge i j k ν x| ≤ 1 := by
  rw [← sub_zero x, ← table_replicate h]
  exact abs_table_le_one hij ν _ _

theorem charge_nonneg (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (k : ℕ) (x : Site) :
    0 ≤ charge i j k ν x := by
  rw [← sub_zero x, ← table_replicate h.stationary]
  exact Chain.table_nonneg hij h _ _

theorem charge_one (h : IsTranslationInvariant ν) (hs : IsIsotropic ν) (x : Site) :
    charge i j 1 ν x = 2 / (N : ℝ) * spinTwoPoint ν x := by
  have hc (k : Fin N) (y : Site) : Continuous fun σ : SpinConfiguration N => (σ y).val k :=
    (EuclideanSpace.proj k).continuous.comp (continuous_spin N y)
  have hi (k : Fin N) : Integrable (fun σ : SpinConfiguration N => (σ 0).val k * (σ x).val k)
      ν.toMeasure := ((hc k 0).mul (hc k x)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hp (k : Fin N) := (Critical.spinSymmetric_of_isotropic hs).coordinate_pair h k 0 x
  have hx := table_eq i j ν {0} {x}
  have he (σ : SpinConfiguration N) : (labels i j {0} {x} σ).re =
      (σ 0).val i * (σ x).val i + (σ 0).val j * (σ x).val j := by
    simp [labels, coord]
  simp only [he] at hx
  rw [integral_add (hi i) (hi j), hp, hp, table_pair h, sub_zero] at hx
  rw [hx]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth
end
