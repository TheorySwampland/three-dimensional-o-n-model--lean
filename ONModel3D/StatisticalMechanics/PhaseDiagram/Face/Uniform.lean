module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Bound

/-! The nonuniform activation bound on the magnetization support face.
After choosing signs for each exterior as in Activation.Signs, retain the
mean field term in the integrated inequality of Activation.Bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical (integral_spin_component)
open QuantumFieldTheory.SpinField.Critical.Activation
  (Slot batch errorTerm fieldState gap localError patch signs uniform_gap window)

variable {N : ℕ+} {i j : Fin N} {k : ℕ} {β : ℝ}

theorem integral_patch (e : Fin N) (Λ : Finset Site)
    {μ : ProbabilityMeasure (SpinConfiguration N)}
    (hm : magnetization μ e = spontaneousMagnetization N β)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) :
    (∫ σ, resample β Λ (patch e Λ) σ ∂μ.toMeasure) =
      (Λ.card : ℝ) * spontaneousMagnetization N β := by
  have h := integral_update_of_gibbs hg Λ
    ((patch e Λ).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
  simp only [integral_updateLaw] at h
  rw [← h]
  change (∫ σ, ∑ x ∈ Λ, (σ x).val e ∂μ.toMeasure) = _
  have hc (x : Site) : Continuous fun σ : SpinConfiguration N => (σ x).val e :=
    (EuclideanSpace.proj e).continuous.comp (continuous_spin N x)
  rw [integral_finsetSum _ (fun x _ =>
    (hc x).integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp only [integral_spin_component ht, hm, Finset.sum_const, nsmul_eq_mul]

/-- No measurable choice of the maximizing signs is needed. Only the
absolute error and the mean patch reading are integrated. -/
theorem mean_abs_le (e : Fin N) (Λ A : Finset Site) (ν : ProbabilityMeasure (SpinConfiguration N))
    (p : Fin k → Slot i j) (b : Fin k → Bool) {s h B : ℝ} (hs : 0 ≤ s)
    {μ : ProbabilityMeasure (SpinConfiguration N)}
    (hm : magnetization μ e = spontaneousMagnetization N β)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (hb : ∀ σ : SpinConfiguration N, ∀ c : Site → Fin k → Bool,
      s * ∑ a ∈ A, gap β Λ ν p σ a (c a) + h * resample β Λ (patch e Λ) σ ≤ B) :
    s * ∑ a ∈ A, localError β Λ (window p b) (readings ν (window p b)) μ a ≤
      2 ^ k * (B - h * Λ.card * spontaneousMagnetization N β) := by
  let G := fun a σ => |gap β Λ ν p σ a b|
  let H := fun σ => h * resample β Λ (patch e Λ) σ
  let X := fun σ => s * ∑ a ∈ A, G a σ
  have hc (a : Site) : Continuous (G a) :=
    ((continuous_resample _ _ _).sub continuous_const).abs
  have hx : Continuous X := (continuous_finsetSum _ (fun a _ => hc a)).const_mul s
  have hh : Continuous H := (continuous_resample _ _ _).const_mul h
  have hu (σ : SpinConfiguration N) : X σ + 2 ^ k * H σ ≤ 2 ^ k * B := by
    obtain ⟨c, hsign⟩ := signs β Λ ν p σ
    have ha := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := A)
      fun a _ => hsign a b) hs
    rw [← Finset.mul_sum, mul_left_comm] at ha
    refine (add_le_add ha (le_refl (2 ^ k * H σ))).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hb σ c) (by positivity)
  have hi := integral_mono (μ := μ.toMeasure)
    ((hx.add (hh.const_mul (2 ^ k))).integrable_of_hasCompactSupport (.of_compactSpace _))
    (integrable_const (2 ^ k * B)) hu
  change (∫ σ, X σ + 2 ^ k * H σ ∂μ.toMeasure) ≤ _ at hi
  rw [integral_const, probReal_univ, one_smul, integral_add
    (hx.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hh.const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)), integral_const_mul]
    at hi
  dsimp only [X, H] at hi
  rw [integral_const_mul, integral_finsetSum _ (fun a _ =>
    (hc a).integrable_of_hasCompactSupport (.of_compactSpace _)), integral_const_mul,
    integral_patch e Λ hm ht hg] at hi
  rw [mul_sub, le_sub_iff_add_le, mul_assoc h]
  exact hi

variable {h δ C : ℝ} {T : Type} [AddCommGroup T] [Fintype T] {q : Site →+ T}

theorem uniform_mean (e : Fin N) (r : ℕ)
    (hi : Set.InjOn q (neighborhood (box (r+1)) : Set Site))
    (A : Finset Site) (p : Fin k → Slot i j) (b : Fin k → Bool)
    (ha : ∀ a ∈ A, ∀ t : Fin k, a + (p t).1 ∈ box (r+1))
    (hh : 0 < h) (hh' : h ≤ 1) (hd : 0 < δ)
    {μ : ProbabilityMeasure (SpinConfiguration N)}
    (hm : magnetization μ e = spontaneousMagnetization N β)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (he : errorTerm β q e h r - h * (box (r+1)).card * spontaneousMagnetization N β ≤
      δ^2 * h * A.card)
    (hb : ∀ c : Site → Fin k → Bool,
      (∫ τ, batch A p c (δ*h) τ ∂(fieldState β q e h).toMeasure) ≤
        Real.exp (δ*h * (∑ a ∈ A, readings (fieldState β q e h) (window p (c a))) +
          C * δ^2 * h * A.card)) :
    ∑ a ∈ A, localError β (box (r+1)) (window p b)
      (readings (fieldState β q e h) (window p b)) μ a ≤
      A.card * (2^k * (1+C+((3/2 : ℝ)^k)^2) * δ) := by
  apply le_of_mul_le_mul_left _ (mul_pos hd hh)
  refine (mean_abs_le e (box (r+1)) A (fieldState β q e h) p b (mul_pos hd hh).le
    hm ht hg fun σ c => uniform_gap e r hi A p c ha hh hd σ (hb c)).trans ?_
  have hsq : (A.card : ℝ) * (δ*h * (3/2 : ℝ)^k)^2 ≤
      A.card * (δ^2 * h * ((3/2 : ℝ)^k)^2) := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by nlinarith : h^2 ≤ h) (sq_nonneg _))
        (sq_nonneg _)) (Nat.cast_nonneg _)
  rw [add_sub_right_comm, add_sub_right_comm]
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add he (le_refl _)) hsq)
    (by positivity : (0 : ℝ) ≤ 2^k)).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face
