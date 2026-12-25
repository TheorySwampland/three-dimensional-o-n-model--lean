module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Table

/-! The Cauchy inequality of the marks for weights with a density: a sum over the lattice
with the weight of each cell is an integral, and the mark which occurs once is averaged
as well. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Set
open Growth (table triple)
open Tensor (corner measurable_corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R : ℕ} {h φ W : Space → ℝ} {S : Finset Site}

theorem integral_cell (hi : Integrable h) (hS : ∀ y, h y ≠ 0 → corner R y ∈ S) (F : Site → ℝ) :
    ∫ y, h y * F (corner R y) = ∑ s ∈ S, (∫ y in corner R ⁻¹' {s}, h y) * F s := by
  have hm (s : Site) : MeasurableSet (corner R ⁻¹' {s}) :=
    measurable_corner R (measurableSet_singleton s)
  have h1 (y : Space) : h y * F (corner R y) =
      ∑ s ∈ S, (corner R ⁻¹' {s}).indicator h y * F s := by
    by_cases h0 : h y = 0
    · rw [h0,zero_mul,Finset.sum_eq_zero]
      intro s _
      by_cases hs : y ∈ corner R ⁻¹' {s}
      · rw [indicator_of_mem hs,h0,zero_mul]
      · rw [indicator_of_notMem hs,zero_mul]
    · have h2 (s : Site) (hs : s ≠ corner R y) : (corner R ⁻¹' {s}).indicator h y * F s = 0 := by
        have h3 : y ∉ corner R ⁻¹' {s} := fun h => hs (mem_singleton_iff.mp h).symm
        rw [indicator_of_notMem h3,zero_mul]
      have h3 : y ∈ corner R ⁻¹' {corner R y} := mem_singleton _
      rw [Finset.sum_eq_single_of_mem _ (hS y h0) fun s _ hs => h2 s hs,indicator_of_mem h3]
  simp only [h1]
  rw [integral_finsetSum _ fun s _ => (hi.indicator (hm s)).mul_const _]
  exact Finset.sum_congr rfl fun s _ => by rw [integral_mul_const,integral_indicator (hm s)]

/-- The mark at `x` against an average of marks. -/
theorem cell_cauchy (hν : Threshold.BoundaryState β ν) (hij : i ≠ j) (h0 : ∀ y, 0 ≤ h y)
    (hi : Integrable h) (hS : ∀ y, h y ≠ 0 → corner R y ∈ S) (a b x : Space) :
    (∫ y, h y * (|swing i j ν R a b x y| / 4)) ^ 2 ≤ mass i j ν R a b x *
      ∫ y, h y * ∫ z, h z * min (mass i j ν R a b x / double i j ν R ^ 2)
        (cost i j ν R a b x y z) := by
  let c (s : Site) : ℝ := ∫ y in corner R ⁻¹' {s}, h y
  have hc (s : Site) : 0 ≤ c s := integral_nonneg h0
  have hb := Growth.double_pos hν hij R
  have hg := Growth.axial_pos hν hij R
  set B := double i j ν R
  set g := axial i j ν R
  let T := triple i j ν (corner R x) (corner R a) (corner R b) / 2
  let t (s : Site) := turn i j ν (corner R a) (corner R b) (corner R x) s
  let U (s u : Site) := third i j ν (corner R a) (corner R b) (corner R x) s u
  have h1 : (∫ y, h y * (|swing i j ν R a b x y| / 4)) =
      (B ^ 2 * g)⁻¹ * ∑ s ∈ S, c s * (|t s| / 4) := by
    have h2 (y : Space) : h y * (|swing i j ν R a b x y| / 4) =
        (B ^ 2 * g)⁻¹ * (h y * (fun s => |t s| / 4) (corner R y)) := by
      rw [swing,abs_div,abs_of_pos (mul_pos (pow_pos hb 2) hg)]
      simp only [t,div_eq_mul_inv]
      ring
    simp only [h2]
    rw [integral_const_mul]
    exact congrArg _ (integral_cell hi hS fun s => |t s| / 4)
  have h3 : (∫ y, h y * ∫ z, h z * min (mass i j ν R a b x / B ^ 2) (cost i j ν R a b x y z)) =
      (B ^ 3 * g)⁻¹ * ∑ s ∈ S, ∑ u ∈ S, c s * c u * min T (U s u) := by
    have h4 (y z : Space) : h z * min (mass i j ν R a b x / B ^ 2) (cost i j ν R a b x y z) =
        (B ^ 3 * g)⁻¹ * (h z * (fun u => min T (U (corner R y) u)) (corner R z)) := by
      have h5 : mass i j ν R a b x / B ^ 2 = (B ^ 3 * g)⁻¹ * T := by
        rw [mass]
        change T / (B * g) / B ^ 2 = _
        field_simp
      have h6 : cost i j ν R a b x y z = (B ^ 3 * g)⁻¹ * U (corner R y) (corner R z) := by
        rw [cost,div_eq_inv_mul]
      rw [h5,h6,← mul_min_of_nonneg _ _ (inv_nonneg.mpr (mul_pos (pow_pos hb 3) hg).le)]
      ring
    have h7 (y : Space) : h y * ∫ z, h z * min (mass i j ν R a b x / B ^ 2)
        (cost i j ν R a b x y z) = (B ^ 3 * g)⁻¹ *
          (h y * (fun s => ∑ u ∈ S, c u * min T (U s u)) (corner R y)) := by
      simp only [h4]
      rw [integral_const_mul]
      have h8 := integral_cell hi hS fun u => min T (U (corner R y) u)
      rw [h8]
      ring
    simp only [h7]
    rw [integral_const_mul]
    refine congrArg _ ((integral_cell hi hS fun s => ∑ u ∈ S, c u * min T (U s u)).trans ?_)
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by ring
  have h8 := fixed_cauchy hν hij S hc (corner R a) (corner R b) (corner R x)
  rw [h1,h3,mul_pow]
  change _ ≤ T / (B * g) * _
  calc _ ≤ (B ^ 2 * g)⁻¹ ^ 2 * (T * ∑ s ∈ S, ∑ u ∈ S, c s * c u * min T (U s u)) :=
        mul_le_mul_of_nonneg_left h8 (by positivity)
    _ = _ := by field_simp

theorem integrable_two (hφ : Integrable φ) (hh : Integrable h) {F : Space × Space → ℝ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ w, |F w| ≤ C) :
    Integrable fun w : Space × Space => φ w.1 * h w.2 * F w :=
  (hφ.mul_prod hh).mul_bdd hF.aestronglyMeasurable (.of_forall hC)

theorem integrable_three (hφ : Integrable φ) (hh : Integrable h) {F : Space × Space × Space → ℝ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ w, |F w| ≤ C) :
    Integrable fun w : Space × Space × Space => φ w.1 * (h w.2.1 * h w.2.2) * F w :=
  (hφ.mul_prod (hh.mul_prod hh)).mul_bdd hF.aestronglyMeasurable (.of_forall hC)

theorem measurable_mass (a b : Space) : Measurable fun x => mass i j ν R a b x := by
  let F (s : Site) : ℝ := triple i j ν s (corner R a) (corner R b) / 2 /
    (double i j ν R * axial i j ν R)
  have e : (fun x => mass i j ν R a b x) = fun x => F (corner R x) := by
    funext x
    simp only [mass,F]
  rw [e]
  exact (measurable_of_countable F).comp (measurable_corner R)

theorem measurable_two (F : Site → Site → ℝ) :
    Measurable fun w : Space × Space => F (corner R w.1) (corner R w.2) :=
  (measurable_of_countable (Function.uncurry F)).comp
    (((measurable_corner R).comp measurable_fst).prodMk ((measurable_corner R).comp measurable_snd))

theorem measurable_swing (a b : Space) :
    Measurable fun w : Space × Space => swing i j ν R a b w.1 w.2 := by
  simp only [swing]
  exact (measurable_two fun s t => turn i j ν (corner R a) (corner R b) s t).div_const _

theorem measurable_cost (a b : Space) :
    Measurable fun w : Space × Space × Space => cost i j ν R a b w.1 w.2.1 w.2.2 := by
  simp only [cost]
  let F (s : Site × Site × Site) : ℝ := third i j ν (corner R a) (corner R b) s.1 s.2.1 s.2.2
  have h : Measurable fun w : Space × Space × Space =>
      (corner R w.1,corner R w.2.1,corner R w.2.2) :=
    ((measurable_corner R).comp measurable_fst).prodMk
      (((measurable_corner R).comp (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_corner R).comp (measurable_snd.comp measurable_snd)))
  exact ((measurable_of_countable F).comp h).div_const _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
