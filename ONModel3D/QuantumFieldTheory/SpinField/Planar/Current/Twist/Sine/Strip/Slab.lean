module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis.Slab
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Radius
import ONModel3D.StatisticalMechanics.Stiffness.Twist.Convex
import MaximalCorrelation.Transfer

/-! Decay of a finite planar sum at the full exponential rate.
Reflection positivity still tests the second difference after an
exponential change of scale. Boundedness then forces monotonicity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Strip

open MeasureTheory ProbabilityTheory Finset StatisticalMechanics
open PhaseDiagram PhaseDiagram.Decay.Product.Axis PhaseDiagram.Decay.Radial

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {φ : Spin N → ℝ} {T : Site → ℝ}

open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2)

/-- A planar reading and its translate give a positive quadratic form. -/
theorem shifted (h : IsReading ν φ T) {A : Finset Site} (hA : ∀ q ∈ A, q 0 = 0)
    (n : ℕ) (z : ℝ) :
    0 ≤ slab T A n - 2 * z * slab T A (n + 1) + z ^ 2 * slab T A (n + 2) := by
  let F (σ : SpinConfiguration N) := ∑ q ∈ A, φ (σ q)
  have hF : IsLocalL2 ν.toMeasure (A : Set Site) F := by
    have hc : Continuous F := continuous_finsetSum _ fun q _ => h.reading_continuous q
    exact ⟨hc.measurable,hc.memLp_of_hasCompactSupport (.of_compactSpace _),
      fun _ _ he => sum_congr rfl fun q hq => congrArg φ (he q hq)⟩
  have hp (s : ℕ) : (Normal.axis 0).pair ν.toMeasure 0 F F s = slab T A s := by
    have hc := covariance_fun_sum_fun_sum' (μ := ν.toMeasure) (s := A) (t := A)
      (X := fun q (σ : SpinConfiguration N) => φ (σ q))
      (Y := fun q (σ : SpinConfiguration N) => φ (σ ((Normal.axis 0).mirror (0 - s) q)))
      (fun q _ => (h.site q).memLp) (fun q _ => (h.site _).memLp)
    refine hc.trans (sum_congr rfl fun q _ => sum_congr rfl fun q' hq' => ?_)
    rw [h.pair]
    congr 1
    have hv : (-(s : ℤ)) • (Pi.single 0 1 : Site) = -Pi.single 0 (s : ℤ) := by
      rw [← Pi.single_smul,← Pi.single_neg]
      simp
    rw [Normal.mirror,Normal.axis_ht,hA q' hq',mul_zero,sub_zero,zero_sub,Normal.axis_v,hv]
    abel
  let m := Normal.axis 0
  let t (x : Site) := m.v + x
  have hT : IsLocalL2 ν.toMeasure (t '' (A : Set Site)) (F ∘ QFTInfra.LatticeMaximalCorrelation.translate m.v) :=
    hF.pullback (θ := t) (h.positive.stationary m.v)
  have hs : (A : Set Site) ⊆ {q | 0 ≤ m.ht q} := by
    intro q hq
    change 0 ≤ (Normal.axis 0).ht q
    rw [Normal.axis_ht,hA q hq,mul_zero]
  have ht : t '' (A : Set Site) ⊆ {q | 0 ≤ m.ht q} := by
    rintro _ ⟨q,hq,rfl⟩
    change 0 ≤ m.ht (m.v + q)
    rw [map_add,m.ht_v]
    exact add_nonneg zero_le_two (hs hq)
  have hv := m.pair_nonneg h.positive ((A.finite_toSet.image t).union A.finite_toSet)
    (Set.union_subset ht hs)
    (((hT.mono Set.subset_union_left).smul (-z)).add (hF.mono Set.subset_union_right)) n
  rw [m.pair_smul_add_self h.positive 0 hT.memLp hF.memLp,m.pair_translate_right,
    m.pair_translate_left h.positive 0 hF.memLp hF.memLp,
    m.pair_translate_left h.positive 0 hF.memLp hF.memLp] at hv
  unfold m at hv
  rw [hp,hp,hp] at hv
  linarith only [hv]

theorem slab_nonneg (h : IsReading ν φ T) (A : Finset Site) (n : ℕ) :
    0 ≤ slab T A n := sum_nonneg fun _ _ => sum_nonneg fun _ _ => h.nonneg _

theorem decay (h : IsReading ν φ T) {A : Finset Site} (hA : ∀ q ∈ A, q 0 = 0)
    {a M : ℝ} (ha : 0 ≤ a) (he : ∀ x, T x * Real.exp (a * rad x) ≤ M) :
    Antitone (fun n : ℕ => Real.exp (a * n) * slab T A n) := by
  refine Stiffness.Twist.antitone_of_convex (B := A.card * (A.card * M)) ?_ ?_
  · intro n
    rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (slab_nonneg h _ _)),
      slab,mul_sum,← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun q hq => ?_
    rw [mul_sum,← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun p hp => ?_
    let x : Site := q - p + Pi.single 0 (n : ℤ)
    have hn : n ≤ rad x := by
      have hh := natAbs_le_rad x 0
      simpa [x,hA q hq,hA p hp] using hh
    rw [mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (h.nonneg x)) (he x)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) ha)
  · intro n
    have hv := mul_nonneg (Real.exp_pos (a * n)).le (shifted h hA n (Real.exp a))
    push_cast
    rw [mul_add,mul_one,Real.exp_add,mul_add,show a * 2 = a + a by ring,
      Real.exp_add,Real.exp_add]
    linarith only [hv]

theorem step (h : IsReading ν φ T) {A : Finset Site} (hA : ∀ q ∈ A, q 0 = 0)
    {a M : ℝ} (ha : 0 ≤ a) (he : ∀ x, T x * Real.exp (a * rad x) ≤ M)
    {R : ℕ} (hR : 64 ≤ a * R) (n : ℕ) :
    64 * slab T A (n + R) ≤ slab T A n := by
  have hb : (64 : ℝ) ≤ Real.exp (a * R) := by
    linarith only [hR,Real.add_one_le_exp (a * R)]
  have hv := decay h hA ha he (Nat.le_add_right n R)
  dsimp only at hv
  rw [Nat.cast_add,mul_add,Real.exp_add,mul_assoc] at hv
  exact (mul_le_mul_of_nonneg_right hb (slab_nonneg h _ _)).trans
    (le_of_mul_le_mul_left hv (Real.exp_pos _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Strip
