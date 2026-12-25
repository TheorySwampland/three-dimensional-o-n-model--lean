module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Positive
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Quartic
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Word

/-! An exponential weight which decreases in the radii of a plane decreases the square of the
second harmonic of its angles, cascade/tilt.md (2) without a tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source

open MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.OrderedPhase.Radial hiding average
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric spinSymmetric_of_isotropic)
open QuantumFieldTheory.SpinField.Critical.AxialComparison

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j k : Fin N}
  {A : Finset (Fin N)}

/-- The second harmonic of a pair of sites and a decreasing weight, on a finite torus. -/
theorem torus_harmonic {V : Type} [AddCommGroup V] [Fintype V] (D : Split A i k) (π : Site →+ V)
    (hβ : 0 ≤ β) {g : (V → ℝ) → ℝ} (hg : Continuous g) (hm : MonotoneOn g (Set.Icc 0 1)) (x y : V) :
    Positive (torusLaw N β π).toMeasure 1
      (fun η => 2 * proj A (η x) (η y) * proj A (η y) (η x) - proj A (η y) (η y) * proj A (η x) (η x))
      (fun η => g fun z => proj A (η z) (η z)) := by
  obtain ⟨c, h⟩ := torus_density (N := N) D π hβ
  set S := torusGraph π hβ le_rfl le_rfl
  let F (z : V → Coords) : ℝ := 2 * left x y z * left y x z - left y y z * left x x z
  let G (z : V → Coords) : ℝ := g fun w => left w w z
  have hF : Continuous F := ((continuous_const.mul (continuous_left x y)).mul (continuous_left y x)).sub
    ((continuous_left y y).mul (continuous_left x x))
  have hG : Continuous G := hg.comp (continuous_pi fun w => continuous_left w w)
  have hdir := D.P.good S.x S.y S.hJ S.hh
  have e1 (u : V → unitInterval) : S.conditional D.P D.Q F u = (u y).val * (radius u x * radius u x) *
      QuantumFieldTheory.SpinField.OrderedPhase.Radial.average D.P.μ D.P.dir S.x S.y S.J S.h
        (triple D.P.dir x y x) u := by
    have := S.conditional_left D.P D.Q u (H := F) (r := 0) (.triple x y x) fun a b => by
      rw [zero_add]
      exact triple_sample D.P D.Q u a b x y x
    rwa [zero_add] at this
  have hu (u : V → unitInterval) : (fun w => (u w).val) ∈ Set.Icc (0 : V → ℝ) 1 :=
    ⟨fun w => (u w).property.1, fun w => (u w).property.2⟩
  have e2 (u : V → unitInterval) (H : (V → Coords) → ℝ) : S.conditional D.P D.Q (H * G) u =
      g (fun w => (u w).val) * S.conditional D.P D.Q H u :=
    conditional_scale S D.P D.Q fun a b => by
      simp only [Pi.mul_apply, G, left_diagonal, mul_comm]
  have e3 (u : V → unitInterval) : S.conditional D.P D.Q G u = g fun w => (u w).val := by
    have := e2 u 1
    rw [one_mul, show (1 : (V → Coords) → ℝ) = fun _ => 1 from rfl, S.conditional_const, mul_one] at this
    exact this
  have h1 := tilted h (J := Empty) Empty.elim (w := fun _ _ => 1) (fun _ => continuous_const)
    (fun _ _ _ => one_pos) hF hG (fun u v huv => by
      rw [e1, e1]
      have h2 := hdir.mono (.triple x y x) huv
      have h3 := hdir.mem (.triple x y x) u
      have h4 : (u y).val ≤ (v y).val := huv y
      have h5 := radius_mono huv x
      have h6 := radius_nonneg u x
      have h7 := (u y).property.1
      have h8 := h6.trans h5
      exact mul_le_mul (mul_le_mul h4 (mul_le_mul h5 h5 h6 h8) (mul_nonneg h6 h6) (h7.trans h4)) h2
        h3.1 (mul_nonneg (h7.trans h4) (mul_nonneg h8 h8))) (fun u v huv => by
      rw [e3, e3]
      exact hm (hu u) (hu v) fun w => huv w) fun u => by
      rw [e2, e3, mul_comm]
  simp only [Finset.univ_eq_empty, Finset.prod_empty] at h1
  simp only [F, G, left, Function.comp_apply, D.left] at h1
  exact h1

/-- The pair in a boundary state. -/
theorem state_harmonic (h : Threshold.BoundaryState β ν) (D : Split A i k) {S : Finset Site}
    {v : Site → ℝ} (hv : ∀ x, 0 ≤ v x) {t : ℝ} (ht : 0 ≤ t) (x y : Site) :
    Positive ν.toMeasure 1
      (fun σ => 2 * proj A (σ x) (σ y) * proj A (σ y) (σ x) - proj A (σ y) (σ y) * proj A (σ x) (σ x))
      (fun σ => -Real.exp (-(t * ∑ z ∈ S, v z * proj A (σ z) (σ z)))) := by
  have hc := continuous_block (N := N) A
  have hF : Continuous fun σ : SpinConfiguration N =>
      2 * proj A (σ x) (σ y) * proj A (σ y) (σ x) - proj A (σ y) (σ y) * proj A (σ x) (σ x) :=
    ((continuous_const.mul (hc x y)).mul (hc y x)).sub ((hc y y).mul (hc x x))
  have hG : Continuous fun σ : SpinConfiguration N =>
      -Real.exp (-(t * ∑ z ∈ S, v z * proj A (σ z) (σ z))) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun z _ =>
      continuous_const.mul (hc z z))).neg).neg
  refine Positive.of_tendsto (Growth.Chain.torus_limit h) continuous_one hF hG (.of_forall fun n => ?_)
  refine (positive_map_iff _ (continuous_extendPeriod N _) continuous_one hF hG).mpr ?_
  let π := dyadicProjection n
  let g (r : DyadicTorus n → ℝ) : ℝ := -Real.exp (-(t * ∑ z ∈ S, v z * r (π z)))
  have hg : Continuous g := by unfold g; fun_prop
  have hm : MonotoneOn g (Set.Icc 0 1) := fun r _ r' _ hr => by
    refine neg_le_neg (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ ht)))
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hr _) (hv z)
  exact torus_harmonic D π h.pos.le hg hm (π x) (π y)

/-- The square of the second harmonic decreases under the exponential weight. -/
theorem gap_tilt (h : Setting β ν i j) (S : Finset Site) {v : Site → ℝ} (hv : ∀ x, 0 ≤ v x)
    (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ σ, gapSquare S v i j σ * heat S v c t i j σ ∂ν.toMeasure ≤
      (∫ σ, gapSquare S v i j σ ∂ν.toMeasure) * ∫ σ, heat S v c t i j σ ∂ν.toMeasure := by
  obtain ⟨A, k, D, -, hD⟩ := Stiffness.Slab.exists_planar h.lower h.upper h.ne
  have hA (s u : Spin N) : proj A s u = s.val i * u.val i + s.val j * u.val j := by
    rw [← D.left, hD, hD]
    rfl
  let E (σ : SpinConfiguration N) : ℝ := Real.exp (-(t * ∑ z ∈ S, v z * proj A (σ z) (σ z)))
  have hc := continuous_block (N := N) A
  have hE : Continuous E :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun z _ =>
      continuous_const.mul (hc z z))).neg
  have e1 (σ : SpinConfiguration N) : heat S v c t i j σ = Real.exp (t * c) * E σ := by
    unfold heat level E gram
    rw [← Real.exp_add, ← Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_congr rfl fun z _ => show v z * proj A (σ z) (σ z) =
      v z * ((σ z).val i * (σ z).val i) + v z * ((σ z).val j * (σ z).val j) by rw [hA]; ring]
    ring
  let F (p : Site × Site) (σ : SpinConfiguration N) : ℝ :=
    2 * proj A (σ p.1) (σ p.2) * proj A (σ p.2) (σ p.1) - proj A (σ p.2) (σ p.2) * proj A (σ p.1) (σ p.1)
  have hF (p : Site × Site) : Continuous (F p) :=
    ((continuous_const.mul (hc _ _)).mul (hc _ _)).sub ((hc _ _).mul (hc _ _))
  have e2 : gapSquare S v i j = fun σ => ∑ p ∈ S ×ˢ S, v p.1 * v p.2 * F p σ := funext fun σ => by
    have hp (k l k' l' : Fin N) : gram S v k l σ * gram S v k' l' σ =
        ∑ p ∈ S ×ˢ S, v p.1 * v p.2 *
          (((σ p.1).val k * (σ p.1).val l) * ((σ p.2).val k' * (σ p.2).val l')) := by
      simp only [gram, Finset.sum_mul_sum, Finset.sum_product]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    have h1 : gapSquare S v i j σ = gram S v i i σ * gram S v i i σ -
        2 * (gram S v i i σ * gram S v j j σ) + gram S v j j σ * gram S v j j σ +
          4 * (gram S v i j σ * gram S v i j σ) := by unfold gapSquare; ring
    have hsw : gram S v i i σ * gram S v j j σ = gram S v j j σ * gram S v i i σ := mul_comm _ _
    rw [h1, two_mul]
    nth_rewrite 2 [hsw]
    rw [hp, hp, hp, hp, hp, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [F, hA]
    ring
  have h1 : Positive ν.toMeasure 1 (gapSquare S v i j) (fun σ => -E σ) := by
    rw [e2]
    exact positive_sum continuous_one hE.neg _ (fun p _ => mul_nonneg (hv _) (hv _)) hF
      fun p _ => state_harmonic h.state D hv ht p.1 p.2
  simp only [Positive, Pi.one_apply, one_mul, integral_const, probReal_univ, one_smul, mul_neg,
    integral_neg] at h1
  have e3 (σ : SpinConfiguration N) : gapSquare S v i j σ * heat S v c t i j σ =
      Real.exp (t * c) * (gapSquare S v i j σ * E σ) := by rw [e1]; ring
  have e4 : ∫ σ, gapSquare S v i j σ * heat S v c t i j σ ∂ν.toMeasure =
      Real.exp (t * c) * ∫ σ, gapSquare S v i j σ * E σ ∂ν.toMeasure := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall e3)
  have e5 : ∫ σ, heat S v c t i j σ ∂ν.toMeasure = Real.exp (t * c) * ∫ σ, E σ ∂ν.toMeasure := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall e1)
  rw [e4, e5]
  have h2 := mul_le_mul_of_nonneg_left (neg_le_neg_iff.mp h1) (Real.exp_pos (t * c)).le
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source
end
