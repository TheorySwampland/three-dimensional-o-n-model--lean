module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Near.Decouple
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Near.Size

/-! The reflected square of centred neutral words times one ordinary window is a combination of
the defects of two products of tables, arrival/hilbert.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace

open MvPolynomial MeasureTheory
open Duration (Window window windowed two windowed_re)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open scoped ComplexConjugate

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {k : Fin 3} {up : Bool} {h : ℤ} {D : ℕ} {q : Window} {P P' M M' : Multiset Window}

/-- The product of positive and negative windows. -/
def legs (P M : Multiset Window) : Word := (P.map leg).prod * (M.map anti).prod

theorem observe_legs (P M : Multiset Window) (σ : SpinConfiguration N) :
    observe i j σ (legs P M) = Duration.spread i j P M σ := by
  simp only [legs, map_mul, map_multiset_prod, Multiset.map_map, Function.comp_def, observe_leg,
    observe_anti, Duration.spread]

theorem integrable_word (W : Word) : Integrable (fun σ : SpinConfiguration N =>
    (observe i j σ W).re) ν.toMeasure :=
  (Complex.continuous_re.comp (continuous_observe i j W)).integrable_of_hasCompactSupport
    (.of_compactSpace _)

/-- The mean of a word. -/
def mean (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Word →ₗ[ℝ] ℝ where
  toFun W := ∫ σ, (observe i j σ W).re ∂ν.toMeasure
  map_add' F G := by
    rw [← integral_add (integrable_word F) (integrable_word G)]
    exact integral_congr_ae (.of_forall fun σ => by simp only [map_add, Complex.add_re])
  map_smul' c F := by
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun σ => by
      simp only [map_smul, Complex.real_smul, Complex.re_ofReal_mul])

theorem mean_legs (P M : Multiset Window) : mean i j ν (legs P M) = windowed i j ν P M := by
  rw [windowed_re]
  exact integral_congr_ae (.of_forall fun σ => congrArg Complex.re (observe_legs P M σ))

/-- A word times `q`, after its mean is subtracted. -/
def centre (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (q : Window) :
    Word →ₗ[ℝ] Word where
  toFun W := (W - C (mean i j ν W)) * leg q
  map_add' F G := by rw [map_add, C_add]; ring
  map_smul' c F := by
    rw [map_smul, RingHom.id_apply, smul_eq_mul, C_mul, ← C_mul', ← C_mul']
    ring

theorem centre_apply (W : Word) : centre i j ν q W = (W - C (mean i j ν W)) * leg q := rfl

theorem spread_image (P M : Multiset Window) (σ : SpinConfiguration N) :
    Duration.spread i j (P.map (image k h)) (M.map (image k h)) σ =
      Duration.spread i j P M (σ ∘ (Normal.axis k).mirror h) := by
  simp only [Duration.spread, Multiset.map_map, Function.comp_def]
  simp only [image, ← window_map, Function.comp_def]

theorem spread_product (P P' M M' : Multiset Window) (σ : SpinConfiguration N) :
    Duration.spread i j (P + P') (M + M') σ = Duration.spread i j P M σ * Duration.spread i j P' M' σ := by
  simp only [Duration.spread, Multiset.map_add, Multiset.prod_add]
  ring

theorem conj_spread (P M : Multiset Window) (σ : SpinConfiguration N) :
    conj (Duration.spread i j P M σ) = Duration.spread i j M P σ := by
  simp only [Duration.spread, map_mul, map_multiset_prod, Multiset.map_map, Function.comp_def,
    Complex.conj_conj]
  exact mul_comm _ _

theorem integral_four {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g u v : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hu : Integrable u μ) (hv : Integrable v μ)
    (a b c : ℝ) : ∫ x, (f x - a * g x - b * u x + c * v x) ∂μ =
      (∫ x, f x ∂μ) - a * (∫ x, g x ∂μ) - b * (∫ x, u x ∂μ) + c * ∫ x, v x ∂μ := by
  have h1 : Integrable (fun x => f x - a * g x) μ := hf.sub (hg.const_mul a)
  have h2 : Integrable (fun x => f x - a * g x - b * u x) μ := h1.sub (hu.const_mul b)
  rw [integral_add h2 (hv.const_mul c), integral_sub h1 (hu.const_mul b),
    integral_sub hf (hg.const_mul a), integral_const_mul, integral_const_mul, integral_const_mul]

theorem reflected_centre : reflected i j ν k h (centre i j ν q (legs P M)) (centre i j ν q (legs P' M')) =
    gap i j ν P (q ::ₘ M'.map (image k h)) M (image k h q ::ₘ P'.map (image k h)) -
      windowed i j ν P' M' * gap i j ν P {q} M {image k h q} := by
  set c := windowed i j ν P M with hc
  set c' := windowed i j ν P' M' with hc'
  set R := M'.map (image k h)
  set R' := P'.map (image k h)
  have hp (σ : SpinConfiguration N) : (observe i j σ (centre i j ν q (legs P M)) *
      conj (observe i j (σ ∘ (Normal.axis k).mirror h) (centre i j ν q (legs P' M')))).re =
      (Duration.spread i j (P + q ::ₘ R) (M + image k h q ::ₘ R') σ).re -
        c' * (Duration.spread i j (P + {q}) (M + {image k h q}) σ).re -
        c * (Duration.spread i j (q ::ₘ R) (image k h q ::ₘ R') σ).re +
        c * c' * (Duration.spread i j {q} {image k h q} σ).re := by
    have h1 : Duration.spread i j (q ::ₘ R) (image k h q ::ₘ R') σ = Duration.spread i j {q} {image k h q} σ *
        conj (Duration.spread i j P' M' (σ ∘ (Normal.axis k).mirror h)) := by
      rw [← Multiset.singleton_add, ← Multiset.singleton_add (image k h q), spread_product,
        spread_image, conj_spread]
    have h2 : Duration.spread i j {q} {image k h q} σ =
        window i j q σ * conj (window i j q (σ ∘ (Normal.axis k).mirror h)) := by
      simp only [Duration.spread, Multiset.map_singleton, Multiset.prod_singleton, image, ← window_map]
    simp only [← Complex.re_ofReal_mul, ← Complex.sub_re, ← Complex.add_re]
    congr 1
    rw [centre_apply, centre_apply, mean_legs, mean_legs, ← hc, ← hc', map_mul, map_mul, map_sub,
      map_sub, observe_C, observe_C, observe_leg, observe_leg, observe_legs, observe_legs,
      spread_product, spread_product P {q}, h1, h2]
    simp only [map_mul, map_sub, Complex.conj_ofReal]
    push_cast
    ring
  have hi (P M : Multiset Window) : Integrable (fun σ => (Duration.spread i j P M σ).re) ν.toMeasure :=
    (Complex.continuous_re.comp (Duration.continuous_spread i j P M)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [reflected, integral_congr_ae (.of_forall hp),
    integral_four (hi _ _) (hi _ _) (hi _ _) (hi _ _), ← windowed_re, ← windowed_re,
    ← windowed_re, ← windowed_re, gap, gap]
  ring

/-- The groups of the page: the windows of the first word, and the ordinary window with
the mirror images. -/
theorem split_legs (hs : Threshold.BoundaryState β ν) (hij : i ≠ j) (hN : 2 ≤ N.val) (hD : 2 ≤ D)
    {K x : ℝ} (hK : 1 ≤ K) (hx : 0 ≤ x) (hx1 : x ≤ √(D:ℝ))
    (hq : 0 ≤ q) (hh : ∀ y, √(D : ℝ) ^ 5 * q y ≤ 1) (hqs : q.support ⊆ box (D / 4))
    (hP : ∀ v ∈ P, IsLeg D (K * x) v) (hM : ∀ v ∈ M, IsLeg D (K * x) v)
    (hP' : ∀ v ∈ P', IsLeg D (K * x) v) (hM' : ∀ v ∈ M', IsLeg D (K * x) v)
    (h1 : ∀ v ∈ P, ∀ w ∈ M, two i j ν v w ≤ K) (h2 : ∀ v ∈ P', ∀ w ∈ M', two i j ν v w ≤ K) :
    Split i j ν (46875 * K ^ 2) (x / √(D:ℝ)) P (q ::ₘ M'.map (image k (height up D))) M
      (image k (height up D) q ::ₘ P'.map (image k (height up D))) := by
  have hr := (Growth.reflected hs).1
  have hD1 : 1 ≤ D := by omega
  have hD0 : (0:ℝ) < D := by exact_mod_cast hD1
  have hy : 0 < √(D:ℝ) := Real.sqrt_pos.mpr hD0
  have hy2 : (D:ℝ) = √(D:ℝ) * √(D:ℝ) := (Real.mul_self_sqrt hD0.le).symm
  have hQ := flat_leg hD hq hh hqs
  set e := x / √(D:ℝ) with he
  have he0 : 0 ≤ e := by positivity
  have he1 : e ≤ 1 := (div_le_one hy).mpr hx1
  have hKK : K ≤ K ^ 2 := by nlinarith
  -- the four kinds of small pairs, and the pair of the ordinary windows
  have small : ∀ {v w}, IsLeg D (K * x) v → IsLeg D (K * x) w →
      two i j ν v (image k (height up D) w) ≤ 46875 * K ^ 2 * e := fun hv hw => by
    refine (far_le hs hN hD1 hv hw).trans ?_
    have : 750 / (D:ℝ) * (K * x * (K * x)) = 750 * K ^ 2 * (e * e) := by
      rw [he]
      nth_rw 1 [hy2]
      field_simp
    rw [this]
    have h3 : e * e ≤ e := mul_le_of_le_one_left he0 he1
    have h4 : 0 ≤ K ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 h4, mul_nonneg h4 he0]
  have cost : 750 / (D:ℝ) * (K * x * √(D:ℝ)) ≤ 46875 * K ^ 2 * e := by
    have : 750 / (D:ℝ) * (K * x * √(D:ℝ)) = 750 * K * e := by
      rw [he]
      nth_rw 1 [hy2]
      field_simp
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_right hKK he0, mul_nonneg (by positivity : 0 ≤ K ^ 2) he0]
  have mixed : ∀ {v}, IsLeg D (K * x) v →
      two i j ν v (image k (height up D) q) ≤ 46875 * K ^ 2 * e := fun hv =>
    (far_le hs hN hD1 hv hQ).trans cost
  have mixed' : ∀ {v}, IsLeg D (K * x) v →
      two i j ν q (image k (height up D) v) ≤ 46875 * K ^ 2 * e := fun hv =>
    (far_le hs hN hD1 hQ hv).trans (by rw [mul_comm (√(D:ℝ))]; exact cost)
  have close : ∀ {v}, IsLeg D (K * x) v → two i j ν q v ≤ 46875 * K ^ 2 * e := fun hv => by
    refine (close_le hs hN hij hD1 hh hqs hv).trans ?_
    rw [mul_div_assoc, ← he, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKK he0) (by norm_num)
  have full : two i j ν q (image k (height up D) q) ≤ 46875 * K ^ 2 := by
    refine (far_le hs hN hD1 hQ hQ).trans ?_
    have : 750 / (D:ℝ) * (√(D:ℝ) * √(D:ℝ)) = 750 := by rw [← hy2]; field_simp
    rw [this]
    nlinarith
  have weak : 46875 * K ^ 2 * e ≤ 46875 * K ^ 2 := mul_le_of_le_one_right (by positivity) he1
  have hK2 : K ≤ 46875 * K ^ 2 := by nlinarith
  refine ⟨fun v mv => ?_, fun v mv => ?_, fun v mv w mw => ?_, fun v hv w mw => ?_, fun v mv w hw => ?_⟩
  · rcases Multiset.mem_add.mp mv with hv | mv
    · exact (hP v hv).nonneg
    rcases Multiset.mem_cons.mp mv with rfl | mv
    · exact hq
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp mv
    exact image_nonneg (hM' u hu).nonneg
  · rcases Multiset.mem_add.mp mv with hv | mv
    · exact (hM v hv).nonneg
    rcases Multiset.mem_cons.mp mv with rfl | mv
    · exact image_nonneg hq
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp mv
    exact image_nonneg (hP' u hu).nonneg
  · rcases Multiset.mem_add.mp mv with hv | mv
    · rcases Multiset.mem_add.mp mw with hw | mw
      · exact (h1 v hv w hw).trans hK2
      rcases Multiset.mem_cons.mp mw with rfl | mw
      · exact (mixed (hP v hv)).trans weak
      obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp mw
      exact (small (hP v hv) (hP' t ht)).trans weak
    rcases Multiset.mem_cons.mp mv with rfl | mv
    · rcases Multiset.mem_add.mp mw with hw | mw
      · exact (close (hM w hw)).trans weak
      rcases Multiset.mem_cons.mp mw with rfl | mw
      · exact full
      obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp mw
      exact (mixed' (hP' t ht)).trans weak
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp mv
    rcases Multiset.mem_add.mp mw with hw | mw
    · rw [two_flip]
      exact (small (hM w hw) (hM' u hu)).trans weak
    rcases Multiset.mem_cons.mp mw with rfl | mw
    · rw [two_image hr, two_flip]
      exact (close (hM' u hu)).trans weak
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp mw
    rw [two_image hr, two_flip]
    exact (h2 t ht u hu).trans hK2
  · rcases Multiset.mem_cons.mp mw with rfl | mw
    · exact mixed (hP v hv)
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp mw
    exact small (hP v hv) (hP' t ht)
  · rcases Multiset.mem_cons.mp mv with rfl | mv
    · exact close (hM w hw)
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp mv
    rw [two_flip]
    exact small (hM w hw) (hM' u hu)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace
end
