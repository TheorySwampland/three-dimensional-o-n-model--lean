module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Space
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal

/-! Changes of the hidden signs and the average over them. The law of independent
uniform spins is unchanged. The average takes a polynomial to a polynomial in
the visible coordinates without raising the degree,
uniform-phase-diagram/center/sign.md, lines 90–100. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection (Poly ev visible)

variable {I : Type} [Fintype I] {N : ℕ+} {a : Fin N}

/-- The value of a sign. -/
def unit (t : ℤˣ) : ℝ := ((t : ℤ) : ℝ)

theorem unit_eq (t : ℤˣ) : unit t = 1 ∨ unit t = -1 := by
  rcases Int.units_eq_one_or t with h | h <;> simp [unit, h]

@[simp] theorem unit_one : unit 1 = 1 := by simp [unit]

@[simp] theorem unit_mul (s t : ℤˣ) : unit (s * t) = unit s * unit t := by simp [unit]

@[simp] theorem unit_sq (t : ℤˣ) : unit t ^ 2 = 1 := by
  rcases unit_eq t with h | h <;> simp [h]

theorem abs_unit (t : ℤˣ) : |unit t| = 1 := by
  rcases unit_eq t with h | h <;> simp [h]

omit [Fintype I] in
@[simp] theorem flip_hidden (ε : I → ℤˣ) (σ : I → Spin N) (i : I) :
    (flip a ε σ i).val a = unit (ε i) * (σ i).val a := by
  simp [flip, unit]

omit [Fintype I] in
theorem flip_other (ε : I → ℤˣ) (σ : I → Spin N) (i : I) {k : Fin N} (hk : k ≠ a) :
    (flip a ε σ i).val k = (σ i).val k := by
  simp [flip, hk]

omit [Fintype I] in
theorem flip_flip (ε δ : I → ℤˣ) (σ : I → Spin N) :
    flip a ε (flip a δ σ) = flip a (ε * δ) σ := by
  funext i
  refine Subtype.ext (PiLp.ext fun k => ?_)
  by_cases hk : k = a
  · subst hk
    simp [mul_assoc]
  · simp only [flip_other _ _ _ hk]

omit [Fintype I] in
@[simp] theorem flip_one (σ : I → Spin N) : flip a 1 σ = σ := by
  funext i
  refine Subtype.ext (PiLp.ext fun k => ?_)
  by_cases hk : k = a
  · subst hk
    simp
  · simp only [flip_other _ _ _ hk]

/-- The change of one coordinate sign as an isometry. -/
def isometry (a : Fin N) (t : ℤˣ) : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N :=
  LinearIsometryEquiv.piLpCongrRight 2 fun k =>
    if k = a ∧ t = -1 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem isometry_apply (t : ℤˣ) (x : SpinSpace N) (k : Fin N) :
    isometry a t x k = if k = a then unit t * x k else x k := by
  change (if k = a ∧ t = -1 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)
    (x k) = _
  by_cases hk : k = a
  · rcases Int.units_eq_one_or t with h | h
    · simp [hk, h]
    · simp [hk, h, unit]
  · simp [hk]

omit [Fintype I] in
theorem flip_eq (ε : I → ℤˣ) (σ : I → Spin N) (i : I) :
    flip a ε σ i = rotateSpin (isometry a (ε i)) (σ i) := by
  refine Subtype.ext (PiLp.ext fun k => ?_)
  change _ = isometry a (ε i) (σ i).val k
  rw [isometry_apply]
  rfl

omit [Fintype I] in
theorem continuous_flip (ε : I → ℤˣ) : Continuous (flip (N := N) a ε) :=
  continuous_pi fun i => by
    simp only [flip_eq]
    exact (rotateSpin (isometry a (ε i))).continuous.comp (continuous_apply i)

theorem integral_flip (ε : I → ℤˣ) (F : (I → Spin N) → ℝ) :
    ∫ σ, F (flip a ε σ) ∂prior I N = ∫ σ, F σ ∂prior I N := by
  let U : (I → Spin N) ≃ₜ (I → Spin N) :=
    Homeomorph.piCongrRight fun i => rotateSpin (isometry a (ε i))
  have hU : ∀ σ, flip a ε σ = U σ := fun σ => funext fun i => flip_eq ε σ i
  have hm : MeasurePreserving U (prior I N) (prior I N) :=
    measurePreserving_pi (fun _ : I => sphereLaw N) (fun _ => sphereLaw N)
      (f := fun i => rotateSpin (isometry a (ε i))) (fun _ => rotateSpin_measurePreserving _)
  simp only [hU]
  exact hm.integral_comp U.measurableEmbedding F

/-- A reading which does not see the hidden signs. -/
def Blind (a : Fin N) (F : (I → Spin N) → ℝ) : Prop := ∀ ε σ, F (flip a ε σ) = F σ

variable [DecidableEq I]

/-- The average over independent uniform hidden signs. -/
def average (a : Fin N) (F : (I → Spin N) → ℝ) (σ : I → Spin N) : ℝ :=
  (Fintype.card (I → ℤˣ) : ℝ)⁻¹ * ∑ ε : I → ℤˣ, F (flip a ε σ)

theorem card_pos : (0 : ℝ) < Fintype.card (I → ℤˣ) := Nat.cast_pos.mpr Fintype.card_pos

theorem blind_average (F : (I → Spin N) → ℝ) : Blind a (average a F) := fun δ σ => by
  simp only [average, flip_flip]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight δ) _ _ fun ε => rfl

theorem continuous_average {F : (I → Spin N) → ℝ} (hF : Continuous F) : Continuous (average a F) :=
  continuous_const.mul (continuous_finsetSum _ fun ε _ => hF.comp (continuous_flip ε))

theorem average_of_blind {F : (I → Spin N) → ℝ} (hF : Blind a F) : average a F = F := by
  funext σ
  simp only [average, hF _ σ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ card_pos.ne', one_mul]

theorem average_mul {F G : (I → Spin N) → ℝ} (hG : Blind a G) (σ : I → Spin N) :
    average a (fun σ => G σ * F σ) σ = G σ * average a F σ := by
  simp only [average, hG _ σ, ← Finset.mul_sum]
  ring

theorem average_add (F G : (I → Spin N) → ℝ) (σ : I → Spin N) :
    average a (fun σ => F σ + G σ) σ = average a F σ + average a G σ := by
  simp only [average, Finset.sum_add_distrib, mul_add]

theorem average_nonneg {F : (I → Spin N) → ℝ} {σ : I → Spin N} (h : ∀ ε, 0 ≤ F (flip a ε σ)) :
    0 ≤ average a F σ :=
  mul_nonneg (inv_nonneg.mpr card_pos.le) (Finset.sum_nonneg fun ε _ => h ε)

theorem average_pos {F : (I → Spin N) → ℝ} {σ : I → Spin N} (h : ∀ ε, 0 < F (flip a ε σ)) :
    0 < average a F σ :=
  mul_pos (inv_pos.mpr card_pos) (Finset.sum_pos (fun ε _ => h ε) Finset.univ_nonempty)

omit [DecidableEq I] in
theorem integrable_of_continuous {F : (I → Spin N) → ℝ} (hF : Continuous F) :
    Integrable F (prior I N) := hF.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem integral_average {F : (I → Spin N) → ℝ} (hF : Continuous F) :
    ∫ σ, average a F σ ∂prior I N = ∫ σ, F σ ∂prior I N := by
  simp only [average, integral_const_mul]
  rw [integral_finsetSum (f := fun (ε : I → ℤˣ) σ => F (flip a ε σ)) _
    fun ε _ => integrable_of_continuous (hF.comp (continuous_flip ε))]
  simp only [integral_flip, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ card_pos.ne', one_mul]

theorem integral_mul_average {F G : (I → Spin N) → ℝ} (hG : Blind a G) (hg : Continuous G)
    (hF : Continuous F) :
    ∫ σ, G σ * average a F σ ∂prior I N = ∫ σ, G σ * F σ ∂prior I N := by
  rw [← integral_average (a := a) (F := fun σ => G σ * F σ) (hg.mul hF)]
  exact integral_congr_ae (ae_of_all _ fun σ => (average_mul hG σ).symm)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign
end
