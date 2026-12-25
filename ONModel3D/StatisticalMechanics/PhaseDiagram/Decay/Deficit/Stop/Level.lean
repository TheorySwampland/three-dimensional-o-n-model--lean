module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Short
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Kernel
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Initial
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Close.Field

/-! The pair tables of a single order before the first report, slow/start.md (1) for the low orders
and slow/junction.md for the orders from `L` on. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open Finset MeasureTheory Endpoint

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem tame_scaled (hN : 2 ≤ N.val) (hij : i ≠ j) (R : ℕ) (S : Finset Site) (x : ↥S) :
    Ladder.Walk.Tame ν.toMeasure (scaled i j ν R S x) := by
  have h := signal_amp hN hij S
  refine ⟨((h.measurable x).div_const _).aestronglyMeasurable,1/√(unit i j ν R),fun σ => ?_⟩
  have h₁ := h.bounded x σ
  rw [scaled,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right h₁ (Real.sqrt_nonneg _)

/-- The pair table of a weight, with the centres of the density and in units of its mass. -/
def startTable (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) (S : Finset Site)
    (g₀ g : SpinConfiguration N → ℝ) (r : ℕ) (x : Fin r → ↥S) (r' : ℕ) (y : Fin r' → ↥S) : ℝ :=
  (∫ σ, g₀ σ * (Tensor.third (tilted ν.toMeasure g) (scaled i j ν R S) x σ *
    Tensor.third (tilted ν.toMeasure g) (scaled i j ν R S) y σ) ∂ν.toMeasure) / ∫ σ, g σ ∂ν.toMeasure

open scoped Classical in
/-- The matrix of one order under a weight is bounded by the matrix under a larger weight, on a
larger family of tables. -/
theorem level_le (hN : 2 ≤ N.val) (hij : i ≠ j) {R r : ℕ} {S S' : Finset Site}
    {g₀ g w : SpinConfiguration N → ℝ} (hg₀ : Integrable g₀ ν.toMeasure)
    (hw : Integrable w ν.toMeasure) (h0 : ∀ σ, 0 ≤ g₀ σ) {c : ℝ} (hc : 0 ≤ c)
    (hz : 1/2 ≤ ∫ σ, g σ ∂ν.toMeasure) (hgw : ∀ σ, 2 * g₀ σ ≤ c * w σ) (h : (Fin r → Site) → ℝ)
    {Y Y' : Type} [Fintype Y] [Fintype Y'] (p : Y → Fin r → ↥S) (p' : Y' → Fin r → ↥S') {f : Y → Y'}
    (hf : Function.Injective f) (hpf : ∀ y b, (p y b).val = (p' (f y) b).val) :
    Schatten.norm 4 (Matrix.of fun y y' : Y => h (fun b => (p y b).val) * h (fun b => (p y' b).val) *
      startTable i j ν R S g₀ g r (p y) r (p y')) ^ (1/2 : ℝ) ≤
      √c * Schatten.norm 4 (gram (fun F => ∫ σ, w σ * F σ ∂ν.toMeasure) fun (y : Y') σ =>
        h (fun b => (p' y b).val) * Tensor.third (tilted ν.toMeasure g) (scaled i j ν R S') (p' y) σ) ^
          (1/2 : ℝ) := by
  let z := ∫ σ, g σ ∂ν.toMeasure
  have hz' : 0 < z := by linarith
  let W (y : Y') (σ : SpinConfiguration N) : ℝ :=
    h (fun b => (p' y b).val) * Tensor.third (tilted ν.toMeasure g) (scaled i j ν R S') (p' y) σ
  have hW (y : Y') : Ladder.Walk.Tame ν.toMeasure (W y) :=
    (Ladder.Walk.Tame.const _).mul (Ladder.Walk.tame_third (tame_scaled hN hij R S') _ _)
  have h₁ (y : Y) (σ : SpinConfiguration N) : h (fun b => (p y b).val) *
      Tensor.third (tilted ν.toMeasure g) (scaled i j ν R S) (p y) σ = W (f y) σ := by
    have h₂ : (fun b => (p y b).val) = fun b => (p' (f y) b).val := funext (hpf y)
    have h₃ : (fun b => scaled i j ν R S (p y b)) = fun b => scaled i j ν R S' (p' (f y) b) :=
      funext fun b => funext fun σ => by rw [scaled,scaled,hpf]
    simp only [W,h₂,Tensor.third,h₃]
  let A : Matrix Y' Y' ℝ := Matrix.of fun y y' => ∫ σ, (z⁻¹ * g₀ σ) * (W y σ * W y' σ) ∂ν.toMeasure
  let B : Matrix Y' Y' ℝ := gram (fun F => ∫ σ, w σ * F σ ∂ν.toMeasure) W
  have h₂ : (Matrix.of fun y y' : Y => h (fun b => (p y b).val) * h (fun b => (p y' b).val) *
      startTable i j ν R S g₀ g r (p y) r (p y')) = A.submatrix f f := by
    ext y y'
    change h (fun b => (p y b).val) * h (fun b => (p y' b).val) *
      startTable i j ν R S g₀ g r (p y) r (p y') =
        ∫ σ, (z⁻¹ * g₀ σ) * (W (f y) σ * W (f y') σ) ∂ν.toMeasure
    rw [startTable,div_eq_inv_mul,← mul_assoc,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [← h₁]
    ring
  have hB : Schatten.Below A (c • B) := by
    have h₃ := Schatten.moment_below (hg₀.const_mul z⁻¹) (hw.const_mul c) (fun σ => ?_) hW
    · have h₄ : (Matrix.of fun y y' => ∫ σ, c * w σ * (W y σ * W y' σ) ∂ν.toMeasure) = c • B := by
        ext y y'
        rw [Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
        change _ = c * ∫ σ, w σ * (W y σ * W y' σ) ∂ν.toMeasure
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun σ => by ring)
      rwa [h₄] at h₃
    · refine le_trans (mul_le_mul_of_nonneg_right ?_ (h0 σ)) (hgw σ)
      rw [inv_le_comm₀ hz' (by norm_num)]
      norm_num at hz ⊢
      exact hz
  have hA : A.PosSemidef := by
    have h₃ := (Schatten.kernel_mean (hg₀.const_mul z⁻¹)
      (fun σ => mul_nonneg (inv_nonneg.mpr hz'.le) (h0 σ)) zero_le_one hW).posSemidef fun y : Y' => y
    simpa only [div_one] using h₃
  rw [h₂,Real.sqrt_eq_rpow,← Real.mul_rpow hc (Schatten.norm_nonneg _ _)]
  refine Real.rpow_le_rpow (Schatten.norm_nonneg _ _) ?_ (by norm_num)
  refine (Schatten.norm_part_le (by norm_num) A hf hf).trans
    ((Schatten.norm_mono (by norm_num) hA hB).trans_eq ?_)
  rw [Schatten.norm_smul (by norm_num),abs_of_nonneg hc]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
