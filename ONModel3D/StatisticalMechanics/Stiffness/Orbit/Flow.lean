module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Residual
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Spin

/-! The plane prediction of the current without its spin part is rigid: along a
smooth wave its slope converges, in every finite order, to the limit of its means,
continuity/orbit-score.md, (1), and continuity/ordered-current.md, (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory QFTInfra.Foundation
open PhaseDiagram (LatticeBond)
open Joint (Compact Test grad div dot bondWeight slope angle cur spin jointField drift
  variation residual HasSystems HasSpinPair)
open Markov (level)
open CenterPlane (observed observed_le)
open QuantumFieldTheory.SpinField.OrderedPhase (Scale newtonPair negativeLaplace)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β κ c m a : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {y : SpinSpace N} {b : RealTest} {u : Fin 3 → RealTest}

theorem variation_spin (c₀ m₀ : ℝ) (b f : RealTest) :
    variation c₀ m₀ b (spin f) = m₀ * ∫ x, b x * f x := by
  have h : dot (grad b) (fun i => spin f (some i)) = 0 := by simp [dot]
  rw [variation, h, mul_zero, zero_add, Joint.spin_none]

theorem below_residual {d : ℝ} (hl : ∀ i, IsBelow d (u i)) (q : ℝ) (i : Option (Fin 3)) :
    IsBelow d (residual q u i) := by
  cases i with
  | none =>
    intro p hp
    rw [Joint.residual_none, smul_apply, IsBelow.div hl p hp, smul_zero]
  | some i =>
    have h : residual q u (some i) = u i := congrFun (Joint.currentPart_residual q u) i
    rw [h]
    exact hl i

/-- The prediction of the current without its spin part is rigid. -/
theorem exists_rigid (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T)
    (hS : HasSystems β ν T y κ c m) (ha : HasSpinPair ν y a) (ha0 : 0 ≤ a) (hκ : κ ≤ c) (q : ℝ)
    (hu : Compact u) {d : ℝ} (hd : d < 0) (hl : ∀ i, IsBelow d (u i))
    (hb : HasCompactSupport (⇑b)) {P : Scale → Finset LatticeBond} (hP : ∀ r, Covers (P r) r b hb) :
    ∃ (C K : ℝ) (M : ℝ → ℝ) (D₂ : Scale → SpinConfiguration N → ℝ),
      (∀ᶠ r in atTop,
        IsTurn (observed N (level 0 0)) ν.toMeasure (rotation (Ward.generator T hT) (angle r b hb))
          (halfEnergy β (P r)) (first β (Ward.generator T hT) (P r) (angle r b hb))
          (second β (Ward.generator T hT) (P r) (angle r b hb) (angle r b hb))
          (third β (Ward.generator T hT) (P r) (angle r b hb) (angle r b hb))
          (fullEnergy N β (angle r b hb)) C K M ∧
        IsReading (observed N (level 0 0)) ν.toMeasure (rotation (Ward.generator T hT) (angle r b hb))
          (halfEnergy β (P r)) (jointField β T (magnetization ν) y r (residual q u))
          (drift β T y r b (residual q u)) (D₂ r) K) ∧
      ∀ L : ℝ, Tendsto (fun r => ∫ σ, condSlope (observed N (level 0 0)) ν.toMeasure
          (first β (Ward.generator T hT) (P r) (angle r b hb))
          (jointField β T (magnetization ν) y r (residual q u)) (drift β T y r b (residual q u)) σ
            ∂ν.toMeasure) atTop (𝓝 L) →
        ∀ p : ℕ, p ≠ 0 → Tendsto (fun r => ∫ σ, |condSlope (observed N (level 0 0)) ν.toMeasure
          (first β (Ward.generator T hT) (P r) (angle r b hb))
          (jointField β T (magnetization ν) y r (residual q u)) (drift β T y r b (residual q u)) σ -
            L| ^ p ∂ν.toMeasure) atTop (𝓝 0) := by
  let B := Ward.generator T hT
  let z := magnetization ν
  let v := residual q u
  have hv : Compact v := Joint.compact_residual q hu
  have hvl := below_residual hl q
  obtain ⟨K₀, hK₀, hKt⟩ := eventually_tame b
  let G₀ := 2 * (8 * dot u u + 2) + 1
  have hG₀ : 0 < G₀ := by linarith [Joint.dot_self_nonneg u]
  let K₁ := K₀ + G₀
  have hK₁ : 0 < K₁ := by positivity
  obtain ⟨C, L₁, M, hturn⟩ := exists_isTurn hβ hν hT hK₁
  obtain ⟨L₂, hread⟩ := exists_isReading_first hβ hν hT K₁
  obtain ⟨L₃, D₂, hD⟩ := exists_joint_slope hT β z y hv hb
  obtain ⟨J₂, hJ₂, h2⟩ := exists_moment_bound hS ha hv 2
  obtain ⟨J₄, hJ₄, h4⟩ := exists_moment_bound hS ha hv 4
  let Q := Real.sqrt ((2 * newtonPair (div u) (div u) + 2) *
    newtonPair (negativeLaplace b) (negativeLaplace b))
  let R₀ := |⟪y, T z⟫_ℝ| * (|q| * Q)
  have hR₀ : 0 ≤ R₀ := by positivity
  let K := |L₁| + |L₂| + |L₃| + J₂ + J₄ + R₀ + 1
  have n1 := abs_nonneg L₁
  have n2 := abs_nonneg L₂
  have n3 := abs_nonneg L₃
  have k1 : L₁ ≤ K := (le_abs_self _).trans (by simp only [K]; linarith)
  have k2 : L₂ ≤ K := (le_abs_self _).trans (by simp only [K]; linarith)
  have k3 : L₃ ≤ K := (le_abs_self _).trans (by simp only [K]; linarith)
  have k4 : J₂ ≤ K := by simp only [K]; linarith
  have k5 : J₄ ≤ K := by simp only [K]; linarith
  have k6 : R₀ ≤ K := by simp only [K]; linarith
  have k7 : 1 ≤ K := by simp only [K]; linarith
  have htame := hKt K₁ (by simp only [K₁]; linarith)
  have hc (k : ℕ) (Q : Finset LatticeBond) (w : LatticeBond → ℝ) := continuous_bondTotal B k Q w
  have hJ (w : Test) (r : Scale) := Joint.continuous_jointField (β := β) (T := T) z y r w
  have hdr {w : Test} (hw : Compact w) (r : Scale) := Joint.continuous_drift (β := β) (T := T) y r b hw
  have evT : ∀ᶠ r in atTop, IsTurn (observed N (level 0 0)) ν.toMeasure (rotation B (angle r b hb))
      (halfEnergy β (P r)) (first β B (P r) (angle r b hb))
      (second β B (P r) (angle r b hb) (angle r b hb)) (third β B (P r) (angle r b hb) (angle r b hb))
      (fullEnergy N β (angle r b hb)) C K M := htame.mono fun r hr => by
    have h := hturn r b hb (P r) hr (hP r).incident
    exact { h with inverse := fun t ht => (h.inverse t ht).trans k1 }
  have evR : ∀ᶠ r in atTop, IsReading (observed N (level 0 0)) ν.toMeasure
      (rotation B (angle r b hb)) (halfEnergy β (P r)) (jointField β T z y r v) (drift β T y r b v)
      (D₂ r) K := by
    filter_upwards [hD, h2] with r h5 h6
    exact ⟨⟨h5.first, h5.second, fun σ => (h5.bound_first σ).trans k3,
      fun σ => (h5.bound_second σ).trans k3⟩, h6.trans k4,
      isBalanced_half hβ hν (hP r).incident (hJ v r) (dependsOn_joint_lower hT r hd hvl)⟩
  refine ⟨C, K, M, D₂, evT.and evR, fun L hL p hp => ?_⟩
  have key : InProb ν.toMeasure atTop (fun r => condSlope (observed N (level 0 0)) ν.toMeasure
      (first β B (P r) (angle r b hb)) (jointField β T z y r v) (drift β T y r b v)) L := by
    refine inProb_condSlope (observed_le N (level 0 0)) evT (fun r => hc 1 _ _) (hJ v) (hdr hv) evR
      (h4.mono fun r h => h.trans k5) hL fun δ hδ => ?_
    obtain ⟨g, k, hg, hk, hgd, hkk, hnear⟩ := prediction_near (q := q) hβ hν hT hS ha ha0 hκ hu hd hl hδ
    have hs : HasCompactSupport (⇑(b + g)) := hb.add hg
    choose P₁ hP₁ using fun r => exists_covers r b hb
    choose P₂ hP₂ using fun r => exists_covers r g hg
    choose P₃ hP₃ using fun r => exists_covers r (b + g) hs
    classical
    let P' (r : Scale) := P₁ r ∪ P₂ r ∪ P₃ r
    have c1 (r : Scale) : Covers (P' r) r b hb :=
      (hP₁ r).mono (Finset.subset_union_left.trans Finset.subset_union_left)
    have c2 (r : Scale) : Covers (P' r) r g hg :=
      (hP₂ r).mono (Finset.subset_union_right.trans Finset.subset_union_left)
    have c3 (r : Scale) : Covers (P' r) r (b + g) hs := (hP₃ r).mono Finset.subset_union_right
    obtain ⟨e, he⟩ := inProb_first hβ hν hT hS ha hb hg hs c1 c2 c3
    have hX (r : Scale) : first β B (P' r) (angle r b hb) = first β B (P r) (angle r b hb) :=
      first_congr B (c1 r).incident (hP r).incident
    have he' : InProb ν.toMeasure atTop (fun r => condSlope (observed N (level 0 0)) ν.toMeasure
        (first β B (P r) (angle r b hb)) (first β B (P' r) (angle r g hg))
        (second β B (P' r) (angle r g hg) (angle r b hb))) e := by
      simpa only [B, hX] using he
    let s := spin (q • k)
    have hsc : Compact s := Joint.compact_spin (hk.smul_left (f := fun _ => q))
    obtain ⟨G₂, hG⟩ := exists_spin_slope (f := q • k) hT β z y (hk.smul_left (f := fun _ => q)) hb
    let ρ := variation (Ward.contact β ν T T 0) ⟪y, T z⟫_ℝ b s
    have hρ : |ρ| ≤ K := by
      have h5 := abs_integral_mul_test_le hb hk hkk
      have h6 : ρ = ⟪y, T z⟫_ℝ * (q * ∫ x, b x * k x) := by
        rw [show ρ = _ from variation_spin _ _ b (q • k), ← integral_const_mul q]
        refine congrArg _ (integral_congr_ae (.of_forall fun x => ?_))
        change b x * (q * k x) = _
        ring
      rw [h6, abs_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (abs_nonneg _))
        (abs_nonneg _)).trans k6
    have hGr : InProb ν.toMeasure atTop (fun r => drift β T y r b s) ρ :=
      inProb_of_sq (fun r => (hdr hsc r).measurable) (fun r => (exists_bound (hdr hsc r)).imp
        fun c h => h.2) (Joint.tendsto_drift hβ hν y b hsc)
    refine ⟨_, _, fun r => third β B (P' r) (angle r g hg) (angle r b hb), _, _, G₂, e, ρ,
      fun r => hc 1 _ _, fun r => hc 2 _ _, ?_, he', ?_, hρ, hGr, hnear P' c2⟩
    · filter_upwards [htame, eventually_square g] with r h5 h6
      exact (hread r b g hb hg (P r) (P' r) h5 (fun Q => (h6 Q).trans
        (by simp only [K₁, G₀]; linarith)) (hP r).incident).mono k2
    · exact hG.mono fun r h => ⟨h.1, h.2.1, fun σ => (h.2.2 σ).trans k7⟩
  obtain ⟨J, -, hJp⟩ := exists_moment_bound hS ha hv (4 * p)
  exact key.condSlope_pow (observed_le N _) (fun r => hc 1 _ _) (hJ v) (hdr hv)
    (hD.mono fun r h => h.bound_first) hp (J := J + (4 * p).factorial * M 1) (by
      filter_upwards [hJp, evT] with r h5 h6
      have hXc := hc 1 (P r) (next 0 (angle r b hb) fun e => β * share e)
      have i1 : Integrable (fun σ => jointField β T z y r v σ ^ (4 * p)) ν.toMeasure :=
        Turn.integrable_continuous ((hJ v r).pow _)
      have i2 : Integrable (fun σ => first β B (P r) (angle r b hb) σ ^ (4 * p)) ν.toMeasure :=
        Turn.integrable_continuous (hXc.pow _)
      have i3 : Integrable (fun σ => ((4 * p).factorial : ℝ) *
          Real.exp (1 * |first β B (P r) (angle r b hb) σ|)) ν.toMeasure :=
        Turn.integrable_continuous (continuous_const.mul (continuous_const.mul hXc.abs).rexp)
      change ∫ σ, (jointField β T z y r v σ ^ (4 * p) +
        first β B (P r) (angle r b hb) σ ^ (4 * p)) ∂ν.toMeasure ≤ _
      rw [integral_add i1 i2]
      refine add_le_add h5 ((integral_mono i2 i3 fun σ => ?_).trans ?_)
      · change first β B (P r) (angle r b hb) σ ^ (4 * p) ≤ _
        have h7 := Real.pow_div_factorial_le_exp _ (abs_nonneg (first β B (P r) (angle r b hb) σ)) (4 * p)
        rw [div_le_iff₀ (by positivity)] at h7
        rw [← Even.pow_abs (show Even (4 * p) from Even.mul_right (by decide) p), one_mul]
        exact h7.trans_eq (mul_comm _ _)
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (h6.moment 1 zero_le_one) (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
