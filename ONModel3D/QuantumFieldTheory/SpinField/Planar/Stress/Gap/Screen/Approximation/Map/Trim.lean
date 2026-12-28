module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Map.Trim.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Bound

/-! # The same radial second moment comparison after a sharp pair cutoff -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Critical NonGaussian MeasureTheory Filter
open Construction
open Construction.Response (mesh mesh_val)

open Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction

variable {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {f : ℕ → Site → Site} {w : ℕ → Site → ℝ} {A d r m : ℕ}
    {C δ ε : ℝ}

private theorem compare_error (ν : ProbabilityMeasure (SpinConfiguration 2))
    {Y Z : Observable} (hY : Continuous Y) (hZ : Continuous Z) {B e : ℝ}
    (he : 0 < e) (he' : e ≤ 1) (hb : e * (B + 2) ≤ ε)
    (hy : (∫ σ, |Y σ|^2 ∂ν.toMeasure) ≤ B)
    (hd : (∫ σ, |Y σ - Z σ|^2 ∂ν.toMeasure) ≤ e^2) :
    (∫ σ, |Z σ|^2 ∂ν.toMeasure) ≤ (∫ σ, |Y σ|^2 ∂ν.toMeasure) + ε := by
  have hi : Integrable (fun σ => |Y σ|^2) ν.toMeasure :=
    (hY.abs.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun σ => |Z σ|^2) ν.toMeasure :=
    (hZ.abs.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hk : Integrable (fun σ => |Y σ - Z σ|^2) ν.toMeasure :=
    ((hY.sub hZ).abs.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hle (σ) : e * |Z σ|^2 ≤
      e * (1+e) * |Y σ|^2 + (e+1) * |Y σ - Z σ|^2 := by
    simp only [sq_abs]
    linarith only [sq_nonneg (e * Y σ + (Y σ - Z σ))]
  have h := integral_mono (hj.const_mul e)
    ((hi.const_mul (e * (1+e))).add (hk.const_mul (e+1))) hle
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add (hi.const_mul _) (hk.const_mul _),
    integral_const_mul, integral_const_mul] at h
  apply (mul_le_mul_iff_right₀ he).mp
  linarith only [h, mul_le_mul_of_nonneg_left hy (sq_nonneg e),
    mul_le_mul_of_nonneg_left hd (show 0 ≤ e+1 by positivity),
    mul_le_mul_of_nonneg_left hb he.le, mul_le_mul_of_nonneg_left he' (sq_nonneg e)]

theorem trimMap_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hn : Tendsto n atTop atTop)
    (t : Transport ν z n f w A) (d : ℕ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᶠ k in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ P : Poly (n k), P.Bound ν d C →
        (∫ σ, |P.trimMapEval δ (f k) (w k) σ|^2 ∂ν.toMeasure) ≤
          (∫ σ, |P.eval σ|^2 ∂ν.toMeasure) + ε := by
  obtain ⟨B,hB,hb⟩ := poly_bound hν d hC
  let e := min 1 (ε/2 / (B + ε/2 + 2))
  have he : 0 < e := by unfold e; positivity
  have he' : e * (B + ε/2 + 2) ≤ ε/2 :=
    (le_div_iff₀ (by positivity : 0 < B + ε/2 + 2)).mp (min_le_right _ _)
  obtain ⟨δ₀,hδ,ht⟩ := trimMap_error hν hS h A d hC he
  refine ⟨δ₀,hδ,?_⟩
  filter_upwards [hn.eventually (eventually_gt_atTop 0), hn.eventually ht, t.injective,
    t.inside,t.bound,t.lipschitz,map_bound hν hS h hn t d hC (half_pos hε)]
    with k hk hu hi hj hw hl hm δ hδ' hd P hp
  have h₁ := hm P hp
  have h₂ := hu δ hδ' hd (f k) (w k) hi hj hw hl P hp
  have h₃ := h₁.trans (add_le_add_left (hb _ hk P hp).1 _)
  refine (compare_error ν (P.continuous_mapEval _ _) (P.continuous_trimMapEval δ _ _)
    he (min_le_left _ _) he' h₃ h₂).trans ?_
  exact (add_le_add_left h₁ (ε/2)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
