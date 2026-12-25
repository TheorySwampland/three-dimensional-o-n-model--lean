module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum.Lateral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! The first two moments in the source `sqrt 2 * (a * s 1 + b * s 3)` of
plateau/tilted.md (5). For a real angle they follow from the rotation of the plane of
the source, and both sides are entire functions of the angle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum

open Filter MeasureTheory
open LayerBridge.Capacity (exchange continuous_exchange)
open Product (value rotateAll value_rotate)
open FixedCenter.Large.Charge
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped Topology

variable {I E : Type*} [Fintype I] [Fintype E] {N : ℕ+} {u v : E → I} {J : E → ℝ} {i j k : Fin N}
  {f : I → ℝ} {S : Finset I} {t : ℝ}

/-- One real component of one spin. -/
def comp (c : Fin N) (x : I) : C(I → Spin N, ℂ) :=
  ⟨fun σ => ((σ x).val c : ℂ), Complex.continuous_ofReal.comp ((EuclideanSpace.proj c).continuous.comp
    (continuous_subtypeVal.comp (continuous_apply x)))⟩

/-- The window of one real component. -/
def axisPart (c : Fin N) (S : Finset I) (f : I → ℝ) : C(I → Spin N, ℂ) :=
  ⟨fun σ => (part c S f σ : ℂ), Complex.continuous_ofReal.comp (continuous_part c S f)⟩

/-- The source of the angle `θ` in the plane of the axes `i` and `k`. -/
def turned (i k : Fin N) (S : Finset I) (f : I → ℝ) (t : ℝ) (θ : ℂ) (σ : I → Spin N) : ℂ :=
  (√2 * t : ℝ) * (Complex.cos θ * axisPart i S f σ + Complex.sin θ * axisPart k S f σ)

/-- The mean in the source of the angle `θ`. -/
def wheel (u v : E → I) (J : E → ℝ) (i k : Fin N) (S : Finset I) (f : I → ℝ) (t : ℝ) (θ : ℂ)
    (F : C(I → Spin N, ℂ)) : ℂ :=
  cmean (exchange u v J) fun σ => F σ * Complex.exp (turned i k S f t θ σ)

theorem continuous_turned (i k : Fin N) (S : Finset I) (f : I → ℝ) (t : ℝ) (θ : ℂ) :
    Continuous (turned (N := N) i k S f t θ) :=
  continuous_const.mul ((continuous_const.mul (axisPart i S f).continuous).add
    (continuous_const.mul (axisPart k S f).continuous))

theorem continuous_wheel (i k : Fin N) (S : Finset I) (f : I → ℝ) (t : ℝ) (θ : ℂ)
    (F : C(I → Spin N, ℂ)) :
    Continuous fun σ => F σ * Complex.exp (turned i k S f t θ σ) :=
  F.continuous.mul (Complex.continuous_exp.comp (continuous_turned i k S f t θ))

theorem wheel_add (θ : ℂ) (F G : C(I → Spin N, ℂ)) : wheel u v J i k S f t θ (F + G) =
    wheel u v J i k S f t θ F + wheel u v J i k S f t θ G := by
  rw [wheel, wheel, wheel, ← cmean_add (continuous_exchange (u := u) (v := v) (J := J) N)
    (continuous_wheel i k S f t θ F) (continuous_wheel i k S f t θ G)]
  exact congrArg _ (funext fun σ => by rw [ContinuousMap.add_apply, add_mul])

theorem wheel_smul (θ c : ℂ) (F : C(I → Spin N, ℂ)) :
    wheel u v J i k S f t θ (c • F) = c * wheel u v J i k S f t θ F := by
  rw [wheel, wheel, ← cmean_const_mul]
  exact congrArg _ (funext fun σ => by rw [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc])

theorem differentiable_wheel (F : C(I → Spin N, ℂ)) :
    Differentiable ℂ fun θ => wheel u v J i k S f t θ F := by
  have hF : Continuous fun p : ℂ × (I → Spin N) => F p.2 := F.continuous.comp continuous_snd
  have hp (c : Fin N) : Continuous fun p : ℂ × (I → Spin N) => axisPart c S f p.2 :=
    (axisPart c S f).continuous.comp continuous_snd
  have hc : Continuous fun p : ℂ × (I → Spin N) => Complex.cos p.1 :=
    Complex.continuous_cos.comp continuous_fst
  have hs : Continuous fun p : ℂ × (I → Spin N) => Complex.sin p.1 :=
    Complex.continuous_sin.comp continuous_fst
  have hT : Continuous fun p : ℂ × (I → Spin N) => turned i k S f t p.1 p.2 :=
    continuous_const.mul ((hc.mul (hp i)).add (hs.mul (hp k)))
  intro θ
  refine (hasDerivAt_cmean (𝕜 := ℂ) (continuous_exchange (u := u) (v := v) (J := J) N)
    (A := fun θ σ => F σ * Complex.exp (turned i k S f t θ σ))
    (B := fun θ σ => F σ * (Complex.exp (turned i k S f t θ σ) * ((√2 * t : ℝ) *
      (-Complex.sin θ * axisPart i S f σ + Complex.cos θ * axisPart k S f σ))))
    (hF.mul (Complex.continuous_exp.comp hT))
    (hF.mul ((Complex.continuous_exp.comp hT).mul (continuous_const.mul
      ((hs.neg.mul (hp i)).add (hc.mul (hp k)))))) (fun θ σ => ?_) θ).differentiableAt
  exact ((((Complex.hasDerivAt_cos θ).mul_const _).add
    ((Complex.hasDerivAt_sin θ).mul_const _)).const_mul _).cexp.const_mul _

/-- The rotation of the source plane acts on the components. -/
theorem rotate_components (hik : i ≠ k) (θ : ℝ) (x : I) (σ : I → Spin N) :
    let τ := rotateAll (((plane hik).single i).turn.rotation θ) σ
    ((τ x).val i = Real.cos θ * (σ x).val i - Real.sin θ * (σ x).val k) ∧
    ((τ x).val k = Real.sin θ * (σ x).val i + Real.cos θ * (σ x).val k) ∧
    ∀ c, c ≠ i → c ≠ k → (τ x).val c = (σ x).val c := by
  intro τ
  have h := value_rotate hik θ (dot x) σ
  rw [← coord_eq, ← coord_eq, coord, coord, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin] at h
  refine ⟨?_, ?_, fun c hi hk => ?_⟩
  · simpa [-Complex.ofReal_cos, -Complex.ofReal_sin] using congrArg Complex.re h
  · have := congrArg Complex.im h
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin] at this
    change (τ x).val k = _
    linarith
  · have hr := (plane hik).coordinate_single (c := i) (by simp [plane]) θ (σ x).val c
    have hz : (plane hik).sign c = 0 := by simp [plane, hi, hk]
    rw [(plane hik).coordinate_zero hz, (plane hik).coordinate_zero hz, Pairing.phase,
      ite_eq_right hi, ite_eq_right (by simpa [plane] using hk), one_mul] at hr
    exact_mod_cast hr

theorem rotate_parts (hik : i ≠ k) (θ : ℝ) (S : Finset I) (f : I → ℝ) (σ : I → Spin N) :
    let τ := rotateAll (((plane hik).single i).turn.rotation θ) σ
    (part i S f τ = Real.cos θ * part i S f σ - Real.sin θ * part k S f σ) ∧
    (part k S f τ = Real.sin θ * part i S f σ + Real.cos θ * part k S f σ) := by
  intro τ
  constructor
  · simp only [part, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h : (τ x).val i = _ := (rotate_components hik θ x σ).1
    rw [h]; ring
  · simp only [part, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h : (τ x).val k = _ := (rotate_components hik θ x σ).2.1
    rw [h]; ring

/-- At a real angle the source is turned back to the first axis. -/
theorem wheel_real (hik : i ≠ k) (θ : ℝ) {F G : C(I → Spin N, ℂ)}
    (h : ∀ σ, F (rotateAll (((plane hik).single i).turn.rotation θ) σ) = G σ) :
    wheel u v J i k S f t θ F = wheel u v J i k S f t 0 G := by
  rw [wheel, ← cmean_rotate (((plane hik).single i).turn.rotation θ) (continuous_wheel i k S f t θ F)]
  refine congrArg _ (funext fun σ => ?_)
  rw [h]
  congr 2
  simp only [turned, axisPart, ContinuousMap.coe_mk, (rotate_parts hik θ S f σ).1,
    (rotate_parts hik θ S f σ).2, Complex.cos_zero, Complex.sin_zero]
  have hs : (Real.cos θ : ℂ) * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
    have := Real.cos_sq_add_sin_sq θ
    exact_mod_cast (by linarith : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1)
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast at hs ⊢
  linear_combination ((√2 : ℂ) * t * part i S f σ) * hs

/-- An identity between entire functions is checked at real angles. -/
theorem entire_eq {A B : ℂ → ℂ} (hA : Differentiable ℂ A) (hB : Differentiable ℂ B)
    (h : ∀ θ : ℝ, A θ = B θ) (θ : ℂ) : A θ = B θ := by
  have ha := (hA.differentiableOn (s := Set.univ)).analyticOnNhd isOpen_univ
  have hb := (hB.differentiableOn (s := Set.univ)).analyticOnNhd isOpen_univ
  have hf : ∃ᶠ z in 𝓝[≠] (0 : ℂ), A z = B z := by
    have ht : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun s hs => by simpa using hs⟩
    exact ht.frequently (Frequently.of_forall h)
  exact congrFun (AnalyticOnNhd.eq_of_frequently_eq ha hb hf) θ

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum
end
