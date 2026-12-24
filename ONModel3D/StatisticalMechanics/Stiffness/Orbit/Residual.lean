module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Predict
public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Newton

/-! The slope of the plane prediction of the current without its spin part converges
in probability to the limit of its means. The current is approximated by the first
variation of the half energy in an even direction, the spin by a spin field on the
other side of the plane, continuity/orbit-score.md, section 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory QFTInfra.Foundation
open PhaseDiagram (LatticeBond)
open Joint (Compact Test grad div dot bondWeight slope angle cur spin jointField spinField drift
  variation covariance residual HasSystems HasSpinPair)
open Markov (level)
open CenterPlane (observed observed_le)
open QuantumFieldTheory.SpinField.OrderedPhase (Scale newtonPair newtonPair_smul_left
  newtonPair_smul_right negativeLaplace)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β κ c m a q : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {y : SpinSpace N} {b : RealTest} {u : Fin 3 → RealTest}

/-- Bounds of the pairing of an angle with a test of bounded Newton energy. -/
theorem abs_integral_mul_test_le {k : RealTest} (hb : HasCompactSupport (⇑b))
    (hk : HasCompactSupport (⇑k)) {A : ℝ} (hA : newtonPair k k ≤ A) :
    |∫ x, b x * k x| ≤ Real.sqrt (A * newtonPair (negativeLaplace b) (negativeLaplace b)) := by
  have hc : HasCompactSupport (⇑(negativeLaplace b)) := by
    have h := Joint.compact_div (Joint.compact_grad hb)
    rw [Joint.div_grad] at h
    simpa using h.neg
  have h1 := Joint.newtonPair_sq_le hk hc
  rw [Amplitude.newtonPair_negativeLaplace] at h1
  simp only [mul_comm (b _)]
  exact Real.abs_le_sqrt (h1.trans (mul_le_mul_of_nonneg_right hA (Joint.newtonPair_nonneg hc)))

/-- The approximation of the prediction by a first variation and a spin field. -/
theorem prediction_near (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T)
    (hS : HasSystems β ν T y κ c m) (ha : HasSpinPair ν y a) (ha0 : 0 ≤ a) (hκ : κ ≤ c)
    (hu : Compact u) {d : ℝ} (hd : d < 0) (hl : ∀ i, IsBelow d (u i)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (g k : RealTest) (hg : HasCompactSupport (⇑g)), HasCompactSupport (⇑k) ∧
      dot (grad g) (grad g) ≤ 8 * dot u u + 2 ∧
      newtonPair k k ≤ 2 * newtonPair (div u) (div u) + 2 ∧
      ∀ P : Scale → Finset LatticeBond, (∀ r, Covers (P r) r g hg) → ∀ᶠ r in atTop,
        ∫ σ, |plain ν (fun σ => jointField β T (magnetization ν) y r (residual q u) σ +
          (-1) * first β (Ward.generator T hT) (P r) (angle r g hg) σ) σ -
            jointField β T (magnetization ν) y r (spin (q • k)) σ| ∂ν.toMeasure ≤ δ := by
  let z := magnetization ν
  let η := (δ / 3) ^ 2
  have hη : 0 < η := by positivity
  let ε₁ := min 1 (η / (2 * (c - κ + 1)))
  have h0 : 0 < c - κ + 1 := by linarith
  have hε₁ : 0 < ε₁ := lt_min one_pos (by positivity)
  let ε₂ := η / (2 * (a * q ^ 2 + 1))
  have h0' : 0 < a * q ^ 2 + 1 := by positivity
  have hε₂ : 0 < ε₂ := by positivity
  obtain ⟨g₀, hg₀, hgm, hgd, hge⟩ := exists_even_potential hu hε₁
  obtain ⟨k, hk, ⟨d', hd', hkl⟩, hkk, hkQ⟩ := exists_sheet hu hd hl hε₂
  let g := -g₀
  have hg : HasCompactSupport (⇑g) := hg₀.neg
  have hgg : grad g = -grad g₀ := Joint.gradLinear.map_neg g₀
  have hdot (w : Fin 3 → RealTest) : dot (-w) (-w) = dot w w := by
    rw [← neg_one_smul ℝ w, Joint.dot_smul_left, Joint.dot_smul_right]
    ring
  refine ⟨g, k, hg, hk, ?_, hkk, fun P hP => ?_⟩
  · rw [hgg, hdot]
    linarith [min_le_left 1 (η / (2 * (c - κ + 1)))]
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨t, ⟨ht, h1⟩, h2⟩ := ((hpos.and hge).and (first_near hβ hν hT y hg hP hη)).exists
  let w := u - cutField (below t) (grad g₀)
  have hw : Compact w := fun i => (hu i).sub (compact_cut _ (Joint.compact_grad hg₀ i))
  let e := max d (-t)
  have he : e < 0 := max_lt hd (neg_neg_of_pos ht)
  have hwl (i : Fin 3) : IsBelow e (w i) := fun p hp => by
    change u i p - cut (below t) (grad g₀ i) p = 0
    rw [hl i p ((le_max_left _ _).trans_lt hp),
      isBelow_cut ht (Joint.compact_grad hg₀ i) p ((le_max_right _ _).trans_lt hp), sub_zero]
  have l1 := tendsto_plain_current hβ hν hT hS ha hw he hwl
  have l1' : (c - κ) * newtonPair (div w) (mirrorTest (div w)) < η := by
    refine (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hκ)).trans_lt ?_
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hκ)).trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have hfq : HasCompactSupport (⇑(q • div u)) :=
    (Joint.compact_div hu).smul_left (f := fun _ => q)
  have hkq : HasCompactSupport (⇑(q • k)) := hk.smul_left (f := fun _ => q)
  have hfl : IsBelow d (q • div u) := fun p hp => by
    rw [smul_apply, IsBelow.div hl p hp, smul_zero]
  have hkql : IsBelow d' (mirrorTest (q • k)) := fun p hp => by
    rw [map_smul, smul_apply, hkl p hp, smul_zero]
  have l2 := tendsto_plain_spin hβ hν hT hS ha hfq hkq hd hd' hfl hkql
  have l2' : a * (newtonPair (q • div u) (mirrorTest (q • div u)) -
      2 * newtonPair (q • div u) (q • k) + newtonPair (q • k) (q • k)) < η := by
    have h3 : a * (newtonPair (q • div u) (mirrorTest (q • div u)) -
        2 * newtonPair (q • div u) (q • k) + newtonPair (q • k) (q • k)) =
          a * q ^ 2 * (newtonPair (div u) (mirrorTest (div u)) - 2 * newtonPair (div u) k +
            newtonPair k k) := by
      simp only [map_smul, newtonPair_smul_left, newtonPair_smul_right]
      ring
    rw [h3]
    refine (mul_le_mul_of_nonneg_left hkQ (by positivity)).trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg ha0 (sq_nonneg q)]
  filter_upwards [l1.eventually (gt_mem_nhds l1'), l2.eventually (gt_mem_nhds l2'), h2] with r s1 s2 s3
  let X := first β (Ward.generator T hT) (P r) (angle r g hg)
  let J (v : Test) : SpinConfiguration N → ℝ := jointField β T z y r v
  let w' := cur (cutField (below t) (grad g))
  have hX : Continuous X := continuous_bondTotal _ 1 _ _
  have hJ (v : Test) : Continuous (J v) := Joint.continuous_jointField z y r v
  have hY : Continuous fun σ => X σ + J w' σ := hX.add (hJ w')
  have hsplit (σ : SpinConfiguration N) : J (residual q u) σ + (-1) * X σ =
      J (cur w) σ + ((-1) * (X σ + J w' σ) + J (spin (q • div u)) σ) := by
    have h4 : cur w + w' = cur u - 0 - 0 + (cur w + w' - cur u) := by abel
    have h5 : cur u = cur w - w' := by
      have h6 : cutField (below t) (grad g) = -cutField (below t) (grad g₀) := by
        funext i
        ext p
        change cut (below t) (grad g i) p = -cut (below t) (grad g₀ i) p
        rw [cut_apply (contDiff_below t) (Joint.compact_grad hg i),
          cut_apply (contDiff_below t) (Joint.compact_grad hg₀ i), hgg]
        change _ * -(grad g₀ i p) = _
        ring
      simp only [w', h6, w, map_sub, map_neg]
      abel
    have h7 : J (residual q u) σ = J (cur u) σ + J (spin (q • div u)) σ := joint_add z r _ _ σ
    have h8 : J (cur u) σ = J (cur w) σ - J w' σ := by
      rw [h5]
      exact (Joint.jointLinear β T z y r σ).map_sub _ _
    rw [h7, h8]
    ring
  have hpl (σ : SpinConfiguration N) : plain ν (fun σ => J (residual q u) σ + (-1) * X σ) σ -
      J (spin (q • k)) σ = plain ν (J (cur w)) σ + ((-1) * plain ν (fun σ => X σ + J w' σ) σ +
        (plain ν (J (spin (q • div u))) σ - J (spin (q • k)) σ)) := by
    have h4 : (fun σ => J (residual q u) σ + (-1) * X σ) = fun σ => J (cur w) σ +
        ((-1) * (X σ + J w' σ) + J (spin (q • div u)) σ) := funext hsplit
    have c1 : Continuous fun σ => (-1) * (X σ + J w' σ) := continuous_const.mul hY
    change cond _ _ (fun σ => J (residual q u) σ + (-1) * X σ) σ - _ = _
    have c2 : Continuous fun σ => (-1) * (X σ + J w' σ) + J (spin (q • div u)) σ := c1.add (hJ _)
    rw [h4, cond_add (hJ _) c2, cond_add c1 (hJ _), cond_const_mul]
    ring
  have hm {F : SpinConfiguration N → ℝ} (hF : Continuous F) : Measurable (plain ν F) :=
    (measurable_cond hF).mono (observed_le N _) le_rfl
  have hbd {F : SpinConfiguration N → ℝ} (hF : Continuous F) : ∃ c, ∀ σ, |plain ν F σ| ≤ c :=
    (exists_bound hF).imp fun c h => abs_cond_le h.2
  have third {F : SpinConfiguration N → ℝ} (hF : Measurable F) (hb : ∃ c, ∀ σ, |F σ| ≤ c)
      (h : ∫ σ, F σ ^ 2 ∂ν.toMeasure ≤ η) : ∫ σ, |F σ| ∂ν.toMeasure ≤ δ / 3 :=
    (integral_abs_le_sqrt hF hb).trans ((Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (by positivity)))
  have b3 : ∃ c, ∀ σ, |plain ν (J (spin (q • div u))) σ - J (spin (q • k)) σ| ≤ c := by
    obtain ⟨c₁, h4⟩ := hbd (hJ (spin (q • div u)))
    obtain ⟨c₂, -, h5⟩ := exists_bound (hJ (spin (q • k)))
    exact ⟨c₁ + c₂, fun σ => (abs_sub _ _).trans (add_le_add (h4 σ) (h5 σ))⟩
  have m3 := (hm (hJ (spin (q • div u)))).sub (hJ (spin (q • k))).measurable
  have t1 := third (hm (hJ (cur w))) (hbd (hJ (cur w))) s1.le
  have t2 := third (hm hY) (hbd hY) ((plain_sq_le hY).trans s3)
  have t3 := third m3 b3 (by
    have h4 (f : RealTest) : J (spin f) = spinField z y r f :=
      funext fun σ => congrFun (Joint.jointField_spin _ r f) σ
    simp only [h4]
    exact s2.le)
  have i1 : Integrable (fun σ => |plain ν (J (cur w)) σ|) ν.toMeasure := by
    obtain ⟨c, hc⟩ := hbd (hJ (cur w))
    exact (integrable_bounded (hm (hJ _)) hc).abs
  have i2 : Integrable (fun σ => |plain ν (fun σ => X σ + J w' σ) σ|) ν.toMeasure := by
    obtain ⟨c, hc⟩ := hbd hY
    exact (integrable_bounded (hm hY) hc).abs
  have i3 : Integrable (fun σ => |plain ν (J (spin (q • div u))) σ - J (spin (q • k)) σ|)
      ν.toMeasure := by
    obtain ⟨c, hc⟩ := b3
    exact (integrable_bounded m3 hc).abs
  change ∫ σ, |plain ν (fun σ => J (residual q u) σ + (-1) * X σ) σ - J (spin (q • k)) σ|
    ∂ν.toMeasure ≤ δ
  have i23 : Integrable (fun σ => |plain ν (fun σ => X σ + J w' σ) σ| +
      |plain ν (J (spin (q • div u))) σ - J (spin (q • k)) σ|) ν.toMeasure := i2.add i3
  refine (integral_mono_of_nonneg (.of_forall fun σ => abs_nonneg _) (i1.add i23)
    (.of_forall fun σ => ?_)).trans ?_
  · change |plain ν (fun σ => J (residual q u) σ + (-1) * X σ) σ - J (spin (q • k)) σ| ≤ _ + (_ + _)
    rw [hpl]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans (add_le_add ?_ le_rfl)))
    rw [abs_mul, abs_neg, abs_one, one_mul]
  · rw [integral_add' i1 i23, integral_add i2 i3]
    exact (add_le_add t1 (add_le_add t2 t3)).trans (le_of_eq (by ring))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
