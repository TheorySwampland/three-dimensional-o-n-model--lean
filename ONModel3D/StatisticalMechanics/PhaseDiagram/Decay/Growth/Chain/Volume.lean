module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain.Law

/-! One finite measure on the marks of the open chains of a finite torus,
large-charge/orderhit.md (3), (4) and non-gaussianity/twoplane/average.md.
The pairs of ends are averaged with nonnegative weights, and only tables of
the periodic state occur in the four readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain

open Filter MeasureTheory
open scoped unitInterval
open QuantumFieldTheory.SpinField.Critical.Charge
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation (law)

variable {N : ℕ+} {i j : Fin N} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {β : ℝ}

/-- The law of the marks, for the average over the pairs of ends. -/
def mixture (hβ : 0 ≤ β) (i j : Fin N) (π : Site →+ T) (D : Finset (Site × Site))
    (c : Site × Site → ℝ) : Measure (Site → I) :=
  ∑ p ∈ D, ENNReal.ofReal (c p) • (joint hβ i j π p.1 p.2).map (mark π)

variable (hβ : 0 ≤ β) (π : Site →+ T) (D : Finset (Site × Site)) (c : Site × Site → ℝ)

instance finite_mixture : IsFiniteMeasure (mixture hβ i j π D c) := by
  refine ⟨?_⟩
  rw [mixture,sum_apply]
  refine ENNReal.sum_lt_top.mpr fun p _ => ?_
  rw [smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

variable {c}

theorem integral_mixture (hc : ∀ p, 0 ≤ c p) {f : (Site → I) → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ s, ‖f s‖ ≤ C) :
    (∫ s, f s ∂mixture hβ i j π D c) = ∑ p ∈ D, c p * ∫ u, weight β π p.1 p.2 u *
      ∫ h, f (mark π (u,h)) ∂law (graph hβ π u) (π p.1) (π p.2) ∂discProduct i j T := by
  have hm := measurable_mark i j π
  rw [mixture,integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_smul_measure,ENNReal.toReal_ofReal (hc p),smul_eq_mul,
      integral_map hm.aemeasurable hf.aestronglyMeasurable]
    exact congrArg (c p * ·) (integral_joint hβ π p.1 p.2 (hf.comp hm) (fun q => hb (mark π q)))
  · intro p _
    exact ((integrable_const C).mono' hf.aestronglyMeasurable
      (Eventually.of_forall hb)).smul_measure ENNReal.ofReal_ne_top

omit [DecidableEq T] in
theorem table_moment (h : i ≠ j) (P M : Multiset Site) :
    table i j (torusState N β π) P M = ∫ u, moment β π P M u ∂discProduct i j T :=
  table_torus h β π P M

theorem mixture_mass (h : i ≠ j) (hc : ∀ p, 0 ≤ c p) :
    (mixture hβ i j π D c).real Set.univ =
      ∑ p ∈ D, c p * table i j (torusState N β π) {p.1} {p.2} := by
  have he := integral_mixture (i := i) (j := j) hβ π D hc (f := fun _ => 1) measurable_const
    (C := 1) (fun _ => norm_one.le)
  simp only [integral_const,smul_eq_mul,mul_one] at he
  rw [he]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [table_moment π h]
  exact congrArg (c p * ·) (integral_congr_ae (Eventually.of_forall fun u => fixed_mass hβ π u _ _))

theorem measurable_reading (x : Site) : Measurable fun s : Site → I => (s x : ℝ) :=
  measurable_subtypeVal.comp (measurable_pi_apply x)

theorem mixture_first (h : i ≠ j) (hc : ∀ p, 0 ≤ c p) (x : Site) :
    (∫ s, (s x : ℝ) ∂mixture hβ i j π D c) =
      (∑ p ∈ D, c p * triple i j (torusState N β π) x p.1 p.2) / 2 := by
  rw [integral_mixture hβ π D hc (measurable_reading x) (C := 1) fun s => by
    rw [Real.norm_of_nonneg (s x).2.1]; exact (s x).2.2,Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [triple,table_moment π h,mul_div_assoc,← integral_div]
  exact congrArg (c p * ·) (integral_congr_ae (Eventually.of_forall fun u => fixed_first hβ π u _ _ x))

theorem pair_bound (s : Site → I) (x y : Site) : ‖(s x : ℝ) * s y‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (mul_nonneg (s x).2.1 (s y).2.1)]
  exact (mul_le_of_le_one_right (s x).2.1 (s y).2.2).trans (s x).2.2

theorem mixture_order (h : i ≠ j) (hc : ∀ p, 0 ≤ c p) (x y : Site) :
    |∑ p ∈ D, c p * (table i j (torusState N β π) {p.1,x,x} {p.2,y,y} -
        table i j (torusState N β π) {p.2,x,x} {p.1,y,y})| ≤
      4 * ∫ s, (s x : ℝ) * s y ∂mixture hβ i j π D c := by
  have hm : Measurable fun s : Site → I => (s x : ℝ) * s y :=
    (measurable_reading x).mul (measurable_reading y)
  rw [integral_mixture hβ π D hc hm (fun s => pair_bound s x y),Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [abs_mul,abs_of_nonneg (hc p),mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hc p)
  rw [table_moment π h,table_moment π h,← integral_sub (integrable_moment i j β π _ _)
    (integrable_moment i j β π _ _),← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
    (Eventually.of_forall fun u => fixed_order hβ π u p.1 p.2 x y))
  exact (integrable_inner hβ π p.1 p.2 (hm.comp (measurable_mark i j π))
    (fun q => pair_bound (mark π q) x y)).const_mul 4

theorem list_measurable (w : List Site) :
    Measurable fun s : Site → I => (w.map fun x => (s x : ℝ)).prod := by
  induction w with
  | nil => exact measurable_const
  | cons x w ih => exact (measurable_reading x).mul ih

theorem list_nonneg (w : List Site) (s : Site → I) : 0 ≤ (w.map fun x => (s x : ℝ)).prod :=
  List.prod_nonneg fun r hr => by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
    exact (s x).2.1

theorem list_bound (w : List Site) (s : Site → I) : ‖(w.map fun x => (s x : ℝ)).prod‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (list_nonneg w s)]
  induction w with
  | nil => exact le_rfl
  | cons x w ih => exact (mul_le_of_le_one_right (s x).2.1 ih).trans (s x).2.2

/-- The sum of the charged tables in which the double labels at the sites
of a list of odd length receive their signs. -/
def signed (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (D : Finset (Site × Site))
    (c : Site × Site → ℝ) (w : List Site) : ℝ :=
  (w.permutations.map fun v => ∑ p ∈ D, c p *
    table i j ν (doubles (v.drop (w.length/2))) (ends p.1 p.2 (v.take (w.length/2)))).sum

theorem mixture_odd (h : i ≠ j) (hc : ∀ p, 0 ≤ c p) (w : List Site) (hw : Odd w.length) :
    (∫ s, (w.map fun x => (s x : ℝ)).prod ∂mixture hβ i j π D c) ≤
      signed i j (torusState N β π) D c w := by
  rw [integral_mixture hβ π D hc (list_measurable w) (list_bound w),signed]
  have hs (L : List (List Site)) (F : List Site → Site × Site → ℝ) :
      (L.map fun v => ∑ p ∈ D, c p * F v p).sum = ∑ p ∈ D, c p * (L.map fun v => F v p).sum := by
    induction L with
    | nil => simp
    | cons v L ih => simp [ih,mul_add,Finset.sum_add_distrib]
  rw [hs]
  refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hc p)
  let G (v : List Site) (u : T → Disc i j) := moment β π (doubles (v.drop (w.length/2)))
    (ends p.1 p.2 (v.take (w.length/2))) u
  have hG (L : List (List Site)) : Integrable (fun u => (L.map fun v => G v u).sum) (discProduct i j T) ∧
      (∫ u, (L.map fun v => G v u).sum ∂discProduct i j T) =
        (L.map fun v => ∫ u, G v u ∂discProduct i j T).sum := by
    induction L with
    | nil => simp
    | cons v L ih =>
      have hv : Integrable (G v) (discProduct i j T) := integrable_moment i j β π _ _
      simp only [List.map_cons,List.sum_cons]
      exact ⟨hv.add ih.1,(integral_add hv ih.1).trans (congrArg _ ih.2)⟩
  simp only [table_moment π h]
  change _ ≤ (w.permutations.map fun v => ∫ u, G v u ∂discProduct i j T).sum
  rw [← (hG _).2]
  exact integral_mono_of_nonneg (Eventually.of_forall fun u => mul_nonneg (weight_nonneg β π _ _ u)
    (integral_nonneg fun h => list_nonneg w _)) (hG _).1
    (Eventually.of_forall fun u => fixed_odd hβ π u p.1 p.2 w hw)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain
end
