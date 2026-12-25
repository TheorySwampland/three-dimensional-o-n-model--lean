module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut.Torus

/-! The alternating cut bound for the first arm of a boundary state,
reconnect/transverse.md and summable/duration.md (3). It holds on every torus by the
finite graph inequality and passes to the limit, since each side is a finite moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut

open MeasureTheory Filter
open scoped Topology ComplexConjugate
open QuantumFieldTheory.SpinField.Critical.Charge
open MvPolynomial (X)

variable {N : ℕ+} {i j m : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The cut bound in terms of finite moments. -/
def Bounded (i j m : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (W a : Window)
    (k l : ℕ) : Prop :=
  (a.sum fun x t => t * (2 * excess i j m ν W k x / (k * mass i j ν W k))) ^ (2 * l) *
      mass i j ν W k ≤ k.factorial * (2 * l).factorial * crossed i j ν W a k l

section Torus

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] (p : Site →+ T)
  {W a : Window} (k l : ℕ)

theorem mass_torus (h : i ≠ j) (hβ : 0 ≤ β) (hW : 0 ≤ W) :
    mass i j (torusState N β p) W k * torusPartition N β p =
      moment (torusGraph hβ p) h (fun _ => 1) (arms (lift p W) (p 0) k) := by
  rw [mass, windowed_re, torus_integral hβ p
    (F := fun σ => (spread i j (Multiset.replicate k (unit 0)) (Multiset.replicate k W) σ).re)
    (Complex.continuous_re.comp (continuous_spread i j _ _)),
    div_mul_cancel₀ _ (torusPartition_pos N β p).ne']
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  change _ = (planar (fun t => coord i j (η t)) _).re * 1 * _
  rw [planar_arms p hW, mul_one]

theorem excess_torus (h : i ≠ j) (hi : m ≠ i) (hj : m ≠ j) (hβ : 0 ≤ β) (hW : 0 ≤ W) (x : Site) :
    2 * excess i j m (torusState N β p) W k x * torusPartition N β p =
      moment (torusGraph hβ p) h (fun _ => 1)
        (X (Sum.inl (p x)) * (X (Sum.inr (p x)) * arms (lift p W) (p 0) k)) -
      2 * moment (torusGraph hβ p) h (fun τ => τ (p x) ⟨m, hi, hj⟩ ^ 2)
        (arms (lift p W) (p 0) k) := by
  let S (η : PeriodicConfig N T) : ℝ := (spread i j (Multiset.replicate k (unit 0))
    (Multiset.replicate k W) (extendPeriod p η)).re
  let w (η : PeriodicConfig N T) : ℝ := Real.exp (spinEnergy (torusGraph hβ p) η)
  have hS : Continuous S := Complex.continuous_re.comp
    ((continuous_spread i j _ _).comp (continuous_extendPeriod N p))
  have hw : Continuous w := Real.continuous_exp.comp (continuous_spinEnergy _)
  have h₁ : moment (torusGraph hβ p) h (fun _ => 1)
      (X (Sum.inl (p x)) * (X (Sum.inr (p x)) * arms (lift p W) (p 0) k)) =
      ∫ η, ‖coord i j (η (p x))‖ ^ 2 * S η * w η ∂spinProduct N T := by
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    change (planar (fun t => coord i j (η t)) _).re * 1 * _ = _
    have he : planar (fun t => coord i j (η t))
        (X (Sum.inl (p x)) * (X (Sum.inr (p x)) * arms (lift p W) (p 0) k)) =
        ((‖coord i j (η (p x))‖ ^ 2 : ℝ) : ℂ) * spread i j (Multiset.replicate k (unit 0))
          (Multiset.replicate k W) (extendPeriod p η) := by
      rw [← planar_arms p hW, ← mul_assoc, map_mul, map_mul, Complex.ofReal_pow, ← Complex.mul_conj']
      simp only [planar, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Sum.elim_inl, Sum.elim_inr]
    rw [he, Complex.re_ofReal_mul, mul_one]
  have h₂ : moment (torusGraph hβ p) h (fun τ => τ (p x) ⟨m, hi, hj⟩ ^ 2)
      (arms (lift p W) (p 0) k) =
      ∫ η, (η (p x)).val m ^ 2 * S η * w η ∂spinProduct N T := by
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    change (planar (fun t => coord i j (η t)) _).re *
      (spinProj i j (η (p x))).val ⟨m, hi, hj⟩ ^ 2 * _ = _
    rw [planar_arms p hW, spinProj_apply, mul_comm (Complex.re _)]
  have hc : Continuous fun η : PeriodicConfig N T => ‖coord i j (η (p x))‖ ^ 2 * S η * w η :=
    ((((continuous_coord i j).comp (continuous_apply (p x))).norm.pow 2).mul hS).mul hw
  have hd : Continuous fun η : PeriodicConfig N T => (η (p x)).val m ^ 2 * S η * w η :=
    ((((EuclideanSpace.proj m).continuous.comp (continuous_subtypeVal.comp
      (continuous_apply (p x)))).pow 2).mul hS).mul hw
  have hd₂ : Continuous fun η : PeriodicConfig N T => 2 * ((η (p x)).val m ^ 2 * S η * w η) :=
    continuous_const.mul hd
  rw [excess, torus_integral hβ p (continuous_excess i j m W k x), mul_assoc,
    div_mul_cancel₀ _ (torusPartition_pos N β p).ne', h₁, h₂, ← integral_const_mul,
    ← integral_const_mul, ← integral_sub (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hd₂.integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  change 2 * (S η * (‖coord i j (η (p x))‖ ^ 2 / 2 - (η (p x)).val m ^ 2) * w η) = _
  ring

theorem crossed_torus (h : i ≠ j) (hβ : 0 ≤ β) (hW : 0 ≤ W) (ha : 0 ≤ a) :
    crossed i j (torusState N β p) W a k l * torusPartition N β p =
      moment (torusGraph hβ p) h (fun _ => 1)
        (arms (lift p W) (p 0) k * (plus (lift p a) ^ l * minus (lift p a) ^ l)) := by
  rw [crossed, torus_integral hβ p (continuous_crossed i j W a k l),
    div_mul_cancel₀ _ (torusPartition_pos N β p).ne']
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  change _ = (planar (fun t => coord i j (η t)) _).re * 1 * _
  obtain ⟨hp, hm⟩ := planar_double (i := i) (j := j) p ha η
  rw [map_mul, map_mul, map_pow, map_pow, hp, hm, planar_arms p hW, ← mul_pow, Complex.mul_conj',
    ← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.re_mul_ofReal, mul_one, ← pow_mul]

theorem torus_bounded (h : i ≠ j) (hi : m ≠ i) (hj : m ≠ j) (hβ : 0 ≤ β) (hW : 0 ≤ W) (ha : 0 ≤ a)
    (hk : 1 ≤ k) (hD : 0 < mass i j (torusState N β p) W k) :
    Bounded i j m (torusState N β p) W a k l := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hz := torusPartition_pos N β p
  have hb := graph_bound (torusGraph hβ p) h ⟨m, hi, hj⟩ (lift p W) (lift p a) (p 0) K l
    (by rw [← mass_torus p (K + 1) h hβ hW]; exact mul_pos hD hz)
  let G (t : T) : ℝ := (moment (torusGraph hβ p) h (fun _ => 1)
      (X (Sum.inl t) * (X (Sum.inr t) * arms (lift p W) (p 0) (K + 1))) -
    2 * moment (torusGraph hβ p) h (fun τ => τ t ⟨m, hi, hj⟩ ^ 2) (arms (lift p W) (p 0) (K + 1))) /
      ((K + 1 : ℕ) * moment (torusGraph hβ p) h (fun _ => 1) (arms (lift p W) (p 0) (K + 1)))
  have hs : ∑ t, (lift p a t : ℝ) * G t = a.sum fun x t =>
      t * (2 * excess i j m (torusState N β p) W (K + 1) x /
        ((K + 1 : ℕ) * mass i j (torusState N β p) W (K + 1))) := by
    have he := push_sum p a G
    simp only [smul_eq_mul] at he
    simp only [lift_coe p ha]
    refine he.trans (Finset.sum_congr rfl fun x _ => congrArg (a x * ·) ?_)
    change (_ - _) / _ = _
    rw [← excess_torus p (K + 1) h hi hj hβ hW x, ← mass_torus p (K + 1) h hβ hW, ← mul_assoc,
      mul_div_mul_right _ _ hz.ne']
  change (∑ t, (lift p a t : ℝ) * G t) ^ (2 * l) * _ ≤ _ at hb
  rw [hs, ← mass_torus p (K + 1) h hβ hW, ← crossed_torus p (K + 1) l h hβ hW ha, ← mul_assoc,
    ← mul_assoc] at hb
  exact le_of_mul_le_mul_right hb hz

end Torus

/-- The alternating cut bound, summable/duration.md (3). -/
theorem cut_bound (hν : Threshold.BoundaryState β ν) (h : i ≠ j) (hi : m ≠ i) (hj : m ≠ j) :
    CutBound i j m ν := by
  intro W a k l hW ha hk hA
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hD : 0 < mass i j ν W k := by
    rw [arm_eq] at hA
    exact (div_pos_iff_of_pos_right hf).mp hA
  have hm : Tendsto (fun n => mass i j (torusState N β (dyadicProjection n)) W k) atTop
      (𝓝 (mass i j ν W k)) := tendsto_windowed hν _ _
  have he (x : Site) := tendsto_observe hν (continuous_excess i j m W k x)
  have hc := tendsto_observe hν (continuous_crossed i j W a k l)
  have hk₀ : (k : ℝ) * mass i j ν W k ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hD.ne'
  have hl : Bounded i j m ν W a k l := by
    refine le_of_tendsto_of_tendsto (((tendsto_finsetSum _ fun x _ =>
      (((he x).const_mul 2).div (hm.const_mul _) hk₀).const_mul (a x)).pow (2 * l)).mul hm)
      (hc.const_mul _) ?_
    filter_upwards [hm.eventually (lt_mem_nhds hD)] with n hn
    exact torus_bounded (dyadicProjection n) k l h hi hj hν.pos.le hW ha hk hn
  have hr : (∫ σ, spread i j (Multiset.replicate k (unit 0)) (Multiset.replicate k W) σ *
      ((‖a.sum fun x t => (t : ℂ) * coord i j (σ x) ^ 2‖ ^ (2 * l) : ℝ) : ℂ) ∂ν.toMeasure).re =
      crossed i j ν W a k l :=
    re_mul_real (continuous_spread i j _ _) ((continuous_finsetSum _ fun x _ =>
      continuous_const.mul (((continuous_coord i j).comp (continuous_apply x)).pow 2)).norm.pow _)
  simp only [stay_eq]
  rw [hr, arm_eq, div_div_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hD]
  exact hl.trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut
end
