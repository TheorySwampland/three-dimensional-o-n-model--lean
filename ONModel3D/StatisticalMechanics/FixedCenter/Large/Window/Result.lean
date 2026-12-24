module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Assembly
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.State
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Budget

/-! The exponential moment of disjoint window readings on every large quotient,
the quantitative input of uniform-phase-diagram/center/enlarge.md, lines 33–60.
The bound replaces the total variation estimate of center/smooth.md, (1). The
variance bound and the response to a small field are explicit hypotheses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window

open Filter MeasureTheory LeeYang LayerBridge.Capacity PhaseDiagram
open scoped Topology
open QuantumFieldTheory.SpinField.Critical.Activation (fieldState fieldFactor)
open Response (tilt level continuous_tilt)

variable {N : ℕ+} {β : ℝ} {i j e : Fin N}

/-- The magnetization and the pressure response to a small field, on every covering. -/
def FieldResponse (β : ℝ) (e : Fin N) (C₀ : ℝ) : Prop :=
  ∀ (c : Covering) (h : ℝ), 0 < h → h ≤ 1 → ∀ᶠ n in atTop,
    magnetization (fieldState β (c.map n) e h) e ≤ C₀ * h ^ (1/125 : ℝ) ∧
      Real.log (fieldFactor β (c.map n) e h) ≤
        C₀ * h ^ (126/125 : ℝ) * Fintype.card (c.Cell n)

/-- The plane coordinates of the window at one position. -/
def windowReading {T : Type} [AddCommGroup T] (p : Site →+ T) (i j : Fin N) (S : Finset Site)
    (x : T) (σ : T → Spin N) (y : S × Fin 2) : ℝ := plane i j σ (place p S x y.1, y.2)

theorem continuous_windowReading {T : Type} [AddCommGroup T] (p : Site →+ T) (i j : Fin N)
    (S : Finset Site) (x : T) : Continuous (windowReading (N := N) p i j S x) :=
  continuous_pi fun y => continuous_coord (place p S x y.1) (axis i j y.2)

theorem exists_axis (hN : 4 ≤ N.val) (i j e : Fin N) : ∃ a : Fin N, a ≠ e ∧ a ≠ i ∧ a ≠ j := by
  classical
  have hc : ({e, i, j} : Finset (Fin N)).card < Fintype.card (Fin N) := by
    refine Finset.card_le_three.trans_lt ?_
    rw [Fintype.card_fin]
    exact hN
  rw [← Finset.card_univ] at hc
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  exact ⟨a, ha⟩

/-- Finitely many continuous readings are near their reference means at every
field below a common positive one. -/
theorem exists_common_field (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) (c : Covering)
    (e : Fin N) {ι : Type*} [Finite ι] {f : ι → SpinConfiguration N → ℝ}
    (hf : ∀ k, Continuous (f k)) {η h : ℝ} (hη : 0 < η) (hh : 0 < h) :
    ∃ s₀, 0 < s₀ ∧ s₀ ≤ h ∧ ∀ᶠ n in atTop, ∀ k s, 0 ≤ s → s ≤ s₀ →
      |∫ σ, f k σ ∂(fieldState β (c.map n) e s).toMeasure -
        ∫ σ, f k σ ∂(isotropicState N β).toMeasure| ≤ η := by
  have h1 (k : ι) : ∀ᶠ s₀ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, ∀ s, 0 ≤ s → s ≤ s₀ →
      |∫ σ, f k σ ∂(fieldState β (c.map n) e s).toMeasure -
        ∫ σ, f k σ ∂(isotropicState N β).toMeasure| ≤ η := by
    obtain ⟨s, hs, hn⟩ := exists_field_near hβ hz c e (hf k) hη
    filter_upwards [Ioc_mem_nhdsGT hs] with s₀ hs₀
    exact hn.mono fun n h s' h0 h' => h s' h0 (h'.trans hs₀.2)
  obtain ⟨s₀, h2, h3⟩ := ((eventually_all.mpr h1).and (Ioc_mem_nhdsGT hh)).exists
  exact ⟨s₀, h3.1, h3.2, (eventually_all.mpr h2).mono fun n h k s => h k s⟩

theorem card_separated {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T}
    {S : Finset Site} {Q : Finset T} (hp : Set.InjOn p (S : Set Site)) (hQ : Separated p S Q) :
    (Q.card : ℝ) * S.card ≤ Fintype.card T := by
  have h : Function.Injective fun x : Q × S => place p S x.1 x.2 := by
    rintro ⟨x, d⟩ ⟨y, d'⟩ hxy
    by_cases h : (x : T) = y
    · have hxy' : x = y := Subtype.ext h
      subst hxy'
      exact congrArg (Prod.mk x) (place_injective hp x.val hxy)
    · exact absurd hxy (hQ x x.property y y.property h d d')
  have h1 := Fintype.card_le_of_injective _ h
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe] at h1
  exact_mod_cast h1

/-- The exponential moment of centered window readings, for all sufficiently
large quotients and all families of disjoint translates. -/
theorem exists_window_bound (hN : 12 ≤ N.val) (hβ : 0 < β)
    (hz : spontaneousMagnetization N β = 0) (hij : i ≠ j) (hei : e ≠ i) (hej : e ≠ j)
    (hV : ∀ (c : Covering) (n : ℕ), WaveVariance β (c.map n) i j e) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hR : FieldResponse β e C₀) :
    ∃ K, 0 < K ∧ ∀ (c : Covering) (S : Finset Site), S.Nonempty → ∀ {Θ : Type} [Finite Θ]
      (Y : Θ → (S × Fin 2 → ℝ) → ℝ), (∀ θ, Continuous (Y θ)) → ∀ A : ℝ, 0 < A →
      (∀ θ u, (∀ y, |u y| ≤ 1) → |Y θ u| ≤ A) → ∀ s r h : ℝ, 0 ≤ s → 0 < r → r ≤ 1 → 0 < h →
      2 * h ≤ 1 → 32 * (s * A) ≤ r^2 * h → ∀ ε, 0 < ε → ∀ᶠ n in atTop,
      ∀ (Q : Finset (c.Cell n)) (τ : c.Cell n → Θ), Separated (c.map n) S Q →
        mean (action (N := N) β (c.map n)) (fun σ => Real.exp (s * ∑ x ∈ Q,
            (Y (τ x) (windowReading (c.map n) i j S x σ) -
              ∫ ω, Y (τ x) (localPlane i j S ω) ∂(isotropicState N β).toMeasure))) ≤
          Real.exp (Fintype.card (c.Cell n) * (K * error S.card (s * A) r h + ε)) := by
  classical
  obtain ⟨a, hae, hai, haj⟩ := exists_axis (by omega : 4 ≤ N.val) i j e
  let K₀ := siteBound N (6 * β)
  have hK₀ : 0 ≤ K₀ := siteBound_nonneg (by positivity)
  refine ⟨16 * K₀ + 256 + C₀ + 2000 * Real.sqrt C₀, by positivity, ?_⟩
  intro c S hS Θ _ Y hY A hA hYA s r h hs hr hr1 hh hh1 hsm ε hε
  let η := ε / (7 * (s + 1))
  have hη : 0 < η := by positivity
  have hsη : 7 * s * η ≤ ε := by
    have : 7 * s * η = ε * (s / (s + 1)) := by simp only [η]; field_simp
    rw [this]
    exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).mpr (by linarith))
  have hw (θ : Θ) := Wave.exists_near (hY θ) (hYA θ) (lt_min hA hη)
  choose ω hω hωY using hw
  have hB (θ u) : |(ω θ).value u| ≤ 2 * A :=
    (hω θ u).trans (by linarith only [min_le_left A η])
  have hlc := continuous_localPlane (N := N) i j S
  let f (x : Θ ⊕ Θ) (σ : SpinConfiguration N) : ℝ :=
    x.elim (fun θ => (ω θ).value (localPlane i j S σ))
      (fun θ => ((ω θ).smooth fun _ => r).value (localPlane i j S σ))
  have hf (x) : Continuous (f x) := by
    rcases x with θ | θ
    exacts [(ω θ).continuous_value.comp hlc, ((ω θ).smooth fun _ => r).continuous_value.comp hlc]
  obtain ⟨s₀, hs₀, hs₀h, hnear⟩ := exists_common_field hβ hz c e hf hη hh
  obtain ⟨m₀, hm₀⟩ := pow_unbounded_of_one_lt (h / s₀) (one_lt_two (α := ℝ))
  have hlev : ∀ᶠ n in atTop, ∀ m ∈ Finset.range (m₀ + 1), s₀ * 2 ^ m ≤ 1 →
      level β (c.map n) e (s₀ * 2 ^ m) ≤ C₀ * (s₀ * 2 ^ m) ^ (1/125 : ℝ) := by
    rw [eventually_all_finset]
    intro m _
    by_cases hm : s₀ * 2 ^ m ≤ 1
    · exact (hR c _ (by positivity) hm).mono fun n h _ => h.1
    · exact .of_forall fun n h => absurd h hm
  filter_upwards [hnear, hlev, hR c h hh (by linarith), eventually_injOn c S,
    eventually_bipartite c] with n hn hl hres hinj hbip Q τ hQ
  obtain ⟨C, hC⟩ := hbip inferInstance
  let T := c.Cell n
  let p := c.map n
  let w (x : T) : Wave (T × Fin 2) := (ω (τ x)).push (place p S x)
  let t : ℝ := Fintype.card T
  let q : ℝ := Q.card
  have hA' := Response.continuous_action (N := N) β p
  have H : Windows Q (fun x => Finset.univ.image (place p S x)) w S.card (2 * A) :=
    windows_place hQ τ ω hB
  have hval (x : T) (σ : T → Spin N) : (w x).value (plane i j σ) =
      (ω (τ x)).value (windowReading p i j S x σ) := Wave.push_value _ _ _
  have hsmooth (x : T) (σ : T → Spin N) : ((w x).smooth fun _ => r).value (plane i j σ) =
      ((ω (τ x)).smooth fun _ => r).value (windowReading p i j S x σ) :=
    Wave.push_smooth (place_injective hinj x) _ r _
  have hm (x : T) (s' : ℝ) : mean (tilt β p e s') (fun σ => (w x).value (plane i j σ)) =
      ∫ σ, f (Sum.inl (τ x)) σ ∂(fieldState β p e s').toMeasure := by
    simp only [hval]
    exact mean_place S (ω (τ x)).continuous_value x s'
  have hms (x : T) (s' : ℝ) : mean (tilt β p e s')
      (fun σ => ((w x).smooth fun _ => r).value (plane i j σ)) =
        ∫ σ, f (Sum.inr (τ x)) σ ∂(fieldState β p e s').toMeasure := by
    simp only [hsmooth]
    exact mean_place S ((ω (τ x)).smooth fun _ => r).continuous_value x s'
  have hreading (s' : ℝ) : mean (tilt β p e s') (reading i j Q w r) =
      ∑ x ∈ Q, ∫ σ, f (Sum.inr (τ x)) σ ∂(fieldState β p e s').toMeasure := by
    rw [show reading i j Q w r = fun σ : T → Spin N =>
      ∑ x ∈ Q, ((w x).smooth fun _ => r).value (plane i j σ) from
        funext fun σ => reading_eq i j Q w r σ,
      mean_sum (continuous_tilt β p e s') Q
        (fun x σ => ((w x).smooth fun _ => r).value (plane i j σ))
          fun x => continuous_reading _ i j]
    exact Finset.sum_congr rfl fun x _ => hms x s'
  have hbase := tilt_zero (N := N) (e := e) (β := β) (p := p)
  have hG1 := mean_reading_sub_le (C := 2 * C₀) (α := 1/125) hβ.le hae (hV c n) H (by positivity)
    hr (by positivity) (by norm_num) hs₀ hs₀h fun x h1 h2 =>
      level_le_of_dyadic hC₀ (by norm_num) (by norm_num) hs₀ hh1 hm₀ hl h1 h2
  have hG2 : mean (tilt β p e s₀) (reading i j Q w r) - mean (action β p) (reading i j Q w r) ≤
      q * (2 * η) := by
    rw [← hbase, hreading, hreading, ← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum (g := fun _ => 2 * η) fun x _ => ?_).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
    have h1 := (abs_le.mp (hn (Sum.inr (τ x)) s₀ hs₀.le le_rfl)).2
    have h2 := (abs_le.mp (hn (Sum.inr (τ x)) 0 le_rfl hs₀.le)).1
    linarith only [h1, h2]
  let G := Real.sqrt (2 * (2 * C₀) * q * t) * (2 * A / r) * (2 / (1/125)) * h ^ ((1/125 : ℝ) / 2) +
    q * (2 * η)
  have hG : mean (tilt β p e h) (reading i j Q w r) - mean (action β p) (reading i j Q w r) ≤ G := by
    rw [← sub_add_sub_cancel _ (mean (tilt β p e s₀) (reading i j Q w r))]
    exact add_le_add hG1 hG2
  have hrh : r^2 * h ≤ 1/2 := by
    have h1 : r^2 ≤ 1 := pow_le_one₀ hr.le hr1
    calc r^2 * h ≤ 1 * h := mul_le_mul_of_nonneg_right h1 hh.le
      _ ≤ 1/2 := by linarith only [hh1]
  have hmain := mean_exp_window_le hN hij hβ.le hC hae hai haj hei hej (hV c n) H (by positivity)
    hr hh hs (by linarith only [hsm, hrh]) (by linarith only [hsm]) hres.2 (by positivity)
    (by positivity : 0 ≤ G) hG
  have hle1 (x : T) (σ : T → Spin N) (y) : |windowReading p i j S x σ y| ≤ 1 :=
    abs_coord_le _ _ σ
  have hpoint (x : T) (σ : T → Spin N) : Y (τ x) (windowReading p i j S x σ) -
      ∫ ω, Y (τ x) (localPlane i j S ω) ∂(isotropicState N β).toMeasure ≤
        ((w x).value (plane i j σ) -
          mean (action β p) fun σ => (w x).value (plane i j σ)) + 3 * η := by
    have h1 := (abs_le.mp ((hωY (τ x) _ (hle1 x σ)).trans (min_le_right A η))).1
    have h2 := (abs_le.mp (hn (Sum.inl (τ x)) 0 le_rfl hs₀.le)).2
    have h3 : ∫ σ, f (Sum.inl (τ x)) σ ∂(isotropicState N β).toMeasure ≤
        (∫ ω, Y (τ x) (localPlane i j S ω) ∂(isotropicState N β).toMeasure) + η := by
      have hYc : Continuous fun σ : SpinConfiguration N => Y (τ x) (localPlane i j S σ) :=
        (hY (τ x)).comp hlc
      have hYi : Integrable (fun σ : SpinConfiguration N => Y (τ x) (localPlane i j S σ))
          (isotropicState N β).toMeasure := hYc.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hYη : Integrable (fun σ : SpinConfiguration N => Y (τ x) (localPlane i j S σ) + η)
          (isotropicState N β).toMeasure := hYi.add (integrable_const η)
      have h4 := integral_mono ((hf (Sum.inl (τ x))).integrable_of_hasCompactSupport
        (μ := (isotropicState N β).toMeasure) (.of_compactSpace _)) hYη fun σ => ?_
      · rw [integral_add hYi (integrable_const η)] at h4
        simpa using h4
      · have h5 := (abs_le.mp ((hωY (τ x) (localPlane i j S σ) fun y =>
          (PiLp.norm_apply_le (σ y.1).val _).trans (norm_eq_of_mem_sphere _).le).trans
            (min_le_right A η))).2
        change (ω (τ x)).value (localPlane i j S σ) ≤ Y (τ x) (localPlane i j S σ) + η
        linarith only [h5]
    rw [hval, ← hbase, hm]
    linarith only [h1, h2, h3]
  have hsum (σ : T → Spin N) : s * ∑ x ∈ Q, (Y (τ x) (windowReading p i j S x σ) -
      ∫ ω, Y (τ x) (localPlane i j S ω) ∂(isotropicState N β).toMeasure) ≤
        3 * s * (q * η) + s * ∑ x ∈ Q, ((w x).value (plane i j σ) -
          mean (action β p) fun σ => (w x).value (plane i j σ)) := by
    have h1 := Finset.sum_le_sum fun x (_ : x ∈ Q) => hpoint x σ
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hs
    refine h2.trans_eq ?_
    ring
  have cY : Continuous fun σ : T → Spin N => Real.exp (s * ∑ x ∈ Q,
      (Y (τ x) (windowReading p i j S x σ) -
        ∫ ω, Y (τ x) (localPlane i j S ω) ∂(isotropicState N β).toMeasure)) :=
    (continuous_const.mul (continuous_finsetSum _ fun x _ =>
      ((hY (τ x)).comp (continuous_windowReading p i j S x)).sub continuous_const)).rexp
  have cw : Continuous fun σ : T → Spin N => Real.exp (s * ∑ x ∈ Q, ((w x).value (plane i j σ) -
      mean (action β p) fun σ => (w x).value (plane i j σ))) :=
    (continuous_const.mul (continuous_finsetSum _ fun x _ =>
      (continuous_reading _ i j).sub continuous_const)).rexp
  have hfirst := mean_mono (G := fun σ => Real.exp (3 * s * (q * η)) *
    Real.exp (s * ∑ x ∈ Q, ((w x).value (plane i j σ) -
      mean (action β p) fun σ => (w x).value (plane i j σ)))) hA' cY (continuous_const.mul cw)
        fun σ => by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (hsum σ)
  rw [mean_const_mul] at hfirst
  refine hfirst.trans ((mul_le_mul_of_nonneg_left hmain (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hb := budget (q := q) (t := t) (K₀ := K₀) (C₀ := C₀) (a := s * A) (r := r) (h := h)
    (η := η) (s := s) (Finset.card_pos.mpr hS) (Nat.cast_nonneg _) (card_separated hinj hQ) hK₀ hC₀
    (by positivity) hr hh hs hη.le
  have he : 3 * s * (q * η) + (q * (8 * s * (r^2 * (2 * A * Real.sqrt S.card * K₀)) +
      64 * (s * (2 * A))^2) + (C₀ * h ^ (126/125 : ℝ) * t + 2 * s * G +
        q * (2 * s * (2 * A / r))^2 / h)) =
      q * (16 * (r^2 * (s * A * Real.sqrt S.card * K₀)) + 256 * (s * A)^2) +
        (C₀ * h ^ (126/125 : ℝ) * t +
          (Real.sqrt (4 * C₀ * q * t) * (s * A / r) * 1000 * h ^ (1/250 : ℝ) + 4 * s * (q * η)) +
            q * (16 * (s * A / r)^2) / h) + 3 * s * (q * η) := by
    have e1 : (1/125 : ℝ) / 2 = 1/250 := by norm_num
    have e2 : 2 * (2 * C₀) * q * t = 4 * C₀ * q * t := by ring
    simp only [G, e1, e2]
    ring
  refine he.trans_le (hb.trans ?_)
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hsη) (Nat.cast_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window
end
