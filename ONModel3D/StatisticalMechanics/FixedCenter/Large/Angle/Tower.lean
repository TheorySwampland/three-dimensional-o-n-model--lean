module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Average
public import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Several commuting families of rotations. The conditional averages may be
taken one after another inside the full integral, as in
uniform-phase-diagram/center/angle.md, lines 55–72. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle

open MeasureTheory PhaseDiagram LeeYang

variable {N : ℕ+} {i j : Fin N} (h : i ≠ j) {I L : Type}

theorem move_comm (ι κ : L → I) (y z : L → Circle) (σ : I → Spin N) :
    move h ι y (move h κ z σ) = move h κ z (move h ι y σ) := by
  simp only [move, turn_mul, mul_comm]

variable [Fintype L] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H g : (I → Spin N) → ℝ} {F G : (I → Spin N) → V} (ι : L → I)

/-- The law of the angles with the exponential weight of `H`. -/
def orbitLaw (H : (I → Spin N) → ℝ) (σ : I → Spin N) : Measure (L → Circle) :=
  (XY.product L).tilted fun y => H (move h ι y σ)

/-- The conditional expectation given everything except the angles in the block. -/
def cond (H : (I → Spin N) → ℝ) (F : (I → Spin N) → V) : (I → Spin N) → V :=
  average h ι (fun σ => Real.exp (H σ)) F

theorem orbitLaw_probability (hH : Continuous H) (σ : I → Spin N) :
    IsProbabilityMeasure (orbitLaw h ι H σ) :=
  isProbabilityMeasure_tilted (integrable_orbit h ι hH.rexp σ)

theorem cond_eq (H : (I → Spin N) → ℝ) (F : (I → Spin N) → V) (σ : I → Spin N) :
    cond h ι H F σ = ∫ y, F (move h ι y σ) ∂orbitLaw h ι H σ := by
  rw [orbitLaw, integral_tilted, cond, average, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [smul_smul, div_eq_inv_mul, mass]

omit [NormedSpace ℝ V] in
theorem integrable_cond (hH : Continuous H) (hF : Continuous F) (σ : I → Spin N) :
    Integrable (fun y => F (move h ι y σ)) (orbitLaw h ι H σ) := by
  have := orbitLaw_probability h ι hH σ
  exact (hF.comp (continuous_orbit h ι σ)).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem continuous_cond (hH : Continuous H) (hF : Continuous F) : Continuous (cond h ι H F) :=
  continuous_average h ι hH.rexp (fun _ => Real.exp_pos _) hF

theorem cond_steady (H : (I → Spin N) → ℝ) (F : (I → Spin N) → V) :
    Steady h ι (cond h ι H F) := average_steady h ι _ F

/-- The average of a block reads no angle in a block which its data do not read. -/
theorem cond_steady_of (κ : L → I) (hH : Steady h κ H) (hF : Steady h κ F) :
    Steady h κ (cond h ι H F) := fun z σ => by
  simp only [cond, average, mass, move_comm h ι κ, hH z, hF z]

theorem cond_mono {A B : (I → Spin N) → ℝ} (hH : Continuous H) (hA : Continuous A)
    (hB : Continuous B) (σ : I → Spin N) (hh : ∀ y, A (move h ι y σ) ≤ B (move h ι y σ)) :
    cond h ι H A σ ≤ cond h ι H B σ := by
  rw [cond_eq, cond_eq]
  exact integral_mono (integrable_cond h ι hH hA σ) (integrable_cond h ι hH hB σ) hh

theorem cond_const [CompleteSpace V] (hH : Continuous H) (c : V) (σ : I → Spin N) :
    cond h ι H (fun _ => c) σ = c := by
  have := orbitLaw_probability h ι hH σ
  rw [cond_eq, integral_const, probReal_univ, one_smul]

/-- Jensen's inequality for the exponential. -/
theorem exp_cond_le {A : (I → Spin N) → ℝ} (hH : Continuous H) (hA : Continuous A)
    (σ : I → Spin N) :
    Real.exp (cond h ι H A σ) ≤ cond h ι H (fun σ => Real.exp (A σ)) σ := by
  have := orbitLaw_probability h ι hH σ
  rw [cond_eq, cond_eq]
  exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ => Set.mem_univ _) (integrable_cond h ι hH hA σ)
    (integrable_cond h ι hH hA.rexp σ)

theorem sq_cond_le {A : (I → Spin N) → ℝ} (hH : Continuous H) (hA : Continuous A)
    (σ : I → Spin N) : (cond h ι H A σ)^2 ≤ cond h ι H (fun σ => (A σ)^2) σ := by
  have := orbitLaw_probability h ι hH σ
  rw [cond_eq, cond_eq]
  exact (even_two.convexOn_pow (𝕜 := ℝ)).map_integral_le (continuous_pow 2).continuousOn
    isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _) (integrable_cond h ι hH hA σ)
    (integrable_cond h ι hH (hA.pow 2) σ)

theorem cond_mul {𝕜 : Type*} [RCLike 𝕜] {G F : (I → Spin N) → 𝕜} (hG : Steady h ι G) (H : (I → Spin N) → ℝ)
    (σ : I → Spin N) : cond h ι H (fun σ => G σ * F σ) σ = G σ * cond h ι H F σ := by
  simp only [cond_eq, hG _ σ, integral_const_mul]

variable [Fintype I]

/-- One conditional average inside the full integral. The total weight is
`W`, and its part outside `H` does not read the angles of the block. -/
theorem integral_cond [CompleteSpace V] {W : (I → Spin N) → ℝ} (hW : Continuous W)
    (hH : Continuous H) (hF : Continuous F) (hs : Steady h ι fun σ => W σ - H σ) :
    (∫ σ, Real.exp (W σ) • F σ ∂prior I N) = ∫ σ, Real.exp (W σ) • cond h ι H F σ ∂prior I N := by
  have he (σ : I → Spin N) : Real.exp (W σ) = Real.exp (W σ - H σ) * Real.exp (H σ) := by
    rw [← Real.exp_add, sub_add_cancel]
  have hi := integral_average h ι (w := fun σ => Real.exp (H σ))
    (g := fun σ => Real.exp (W σ - H σ)) hH.rexp (fun _ => Real.exp_pos _) hF
    (hW.sub hH).rexp fun y σ => congrArg Real.exp (hs y σ)
  simp only [he]
  exact hi

variable {K : Type} [DecidableEq K] {κ : K → L → I} {A : K → (I → Spin N) → ℝ}

/-- All blocks in a finite set are averaged independently. -/
theorem integral_prod_cond {𝕜 : Type*} [RCLike 𝕜] {W : (I → Spin N) → ℝ}
    {F : K → (I → Spin N) → 𝕜} {G : (I → Spin N) → 𝕜} (hW : Continuous W) (hA : ∀ k, Continuous (A k))
    (hF : ∀ k, Continuous (F k)) (hG : Continuous G)
    (hs : ∀ k, Steady h (κ k) fun σ => W σ - A k σ)
    (hg : ∀ k, Steady h (κ k) G)
    (ha : ∀ k l, k ≠ l → Steady h (κ l) (A k)) (hf : ∀ k l, k ≠ l → Steady h (κ l) (F k))
    (S : Finset K) :
    (∫ σ, Real.exp (W σ) • (G σ * ∏ k ∈ S, F k σ) ∂prior I N) =
      ∫ σ, Real.exp (W σ) • (G σ * ∏ k ∈ S, cond h (κ k) (A k) (F k) σ) ∂prior I N := by
  suffices hh : ∀ (S : Finset K) (G : (I → Spin N) → 𝕜), Continuous G →
      (∀ k ∈ S, Steady h (κ k) G) →
      (∫ σ, Real.exp (W σ) • (G σ * ∏ k ∈ S, F k σ) ∂prior I N) =
        ∫ σ, Real.exp (W σ) • (G σ * ∏ k ∈ S, cond h (κ k) (A k) (F k) σ) ∂prior I N from
    hh S G hG fun k _ => hg k
  intro S
  induction S using Finset.induction_on with
  | empty => intro G _ _; simp
  | @insert k S hk ih =>
    intro G hG hg
    have hc := continuous_cond h (κ k) (hA k) (hF k)
    have hp : Continuous fun σ => ∏ l ∈ S, F l σ := continuous_finsetProd _ fun l _ => hF l
    have hr : Steady h (κ k) fun σ => G σ * ∏ l ∈ S, F l σ := fun y σ => by
      dsimp only
      rw [hg k (Finset.mem_insert_self _ _)]
      refine congrArg (G σ * ·) (Finset.prod_congr rfl fun l hl => ?_)
      exact hf l k (fun he => hk (he ▸ hl)) y σ
    have h1 := integral_cond h (κ k) (F := fun σ => (G σ * ∏ l ∈ S, F l σ) * F k σ) hW (hA k)
      ((hG.mul hp).mul (hF k)) (hs k)
    have h2 := ih (fun σ => G σ * cond h (κ k) (A k) (F k) σ) (hG.mul hc) fun l hl y σ => by
      have hn : k ≠ l := fun he => hk (he ▸ hl)
      dsimp only
      rw [hg l (Finset.mem_insert_of_mem hl),
        cond_steady_of h (κ k) (κ l) (ha k l hn) (hf k l hn) y σ]
    simp only [Finset.prod_insert hk]
    have e1 (σ : I → Spin N) : G σ * (F k σ * ∏ l ∈ S, F l σ) =
        (G σ * ∏ l ∈ S, F l σ) * F k σ := by ring
    have e2 (σ : I → Spin N) : (G σ * ∏ l ∈ S, F l σ) * cond h (κ k) (A k) (F k) σ =
        (G σ * cond h (κ k) (A k) (F k) σ) * ∏ l ∈ S, F l σ := by ring
    simp only [e1, h1, cond_mul h (κ k) hr, e2]
    rw [h2]
    simp only [mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle
end
