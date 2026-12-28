module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Slope

/-! The divergence integrates to zero when the test function ignores the resampled spin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement

open MeasureTheory Filter
open Stiffness
open Stiffness.Mark
open FixedCenter.Large.Wick (signed energy)
open LeeYang (mean prior partition)
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+}
variable {J : V → V → ℝ} {H : V → SpinSpace N} {f ℓ q a : V → ℝ}
variable {u v : SpinSpace N} {E : Axes N}
variable {F G : (V → Spin N) → ℝ} {A B : Finset V} {C D : ℝ}

open LayerBridge.Capacity (mean_add mean_sub mean_const_mul mean_mono mean_const
  mean_le abs_mean_le)

open Function

theorem slope_line (J : V → V → ℝ) (ℓ q f e ρ t : V → ℝ) (i : V) :
    ∫ s, flowSlope J ℓ q f e ρ i (update t i s) ∂quarter = 0 := by
  have hd (s : ℝ) : HasDerivAt (fun u => flow J ℓ q f e ρ i (update t i u))
      (flowSlope J ℓ q f e ρ i (update t i s)) s := by
    simpa only [update_idem,update_self] using hasDerivAt_flow (J := J) (ℓ := ℓ)
      (r := q) (d := f) (e := e) (ρ := ρ) i (update t i s)
  have hc : Continuous fun s => flowSlope J ℓ q f e ρ i (update t i s) :=
    (continuous_flowSlope i).comp (continuous_const.update i continuous_id)
  rw [integral_quarter,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hd s) (hc.intervalIntegrable _ _),
    flow_zero (update_self i 0 t), flow_half (update_self i _ t),sub_zero,mul_zero]

theorem slope_cancel (J : V → V → ℝ) (ℓ q f e ρ : V → ℝ) (i : V)
    {g : (V → ℝ) → ℝ} (hg : Continuous g) (he : ∀ t s, g (update t i s) = g t) :
    ∫ t, flowSlope J ℓ q f e ρ i t * g t ∂angles V = 0 := by
  have h : Continuous fun t => flowSlope J ℓ q f e ρ i t * g t :=
    (continuous_flowSlope _).mul hg
  rw [angles,integral_resample quarter i (integrable_angles h.continuousOn)]
  simp only [he,integral_mul_const,slope_line,zero_mul,integral_zero]

theorem angle_zero (J : V → V → ℝ) (H : V → SpinSpace N) (E : Axes N)
    (f : V → ℝ) (i : V) (hG : Continuous G)
    (ho : ∀ σ τ, (∀ j, j ≠ i → σ j = τ j) → G σ = G τ) (σ : V → Spin N) :
    (∫ t, score J H E f i (E.points σ t) * G (E.points σ t) *
        angleWeight J (along E.p H) (along E.q H) (E.radii σ) t ∂angles V) = 0 := by
  have hc : Continuous fun t => G (E.points σ t) :=
    hG.comp (f := E.points σ)
      (continuous_pi fun j => (E.continuous_angle (σ j)).comp (continuous_apply j))
  have hu (t : V → ℝ) (s : ℝ) : G (E.points σ (update t i s)) = G (E.points σ t) :=
    ho _ _ fun j hj => by rw [Axes.points,Axes.points,update_of_ne hj]
  simp only [mul_right_comm _ (G _) (angleWeight _ _ _ _ _), score_angle,neg_mul,integral_neg,
    slope_cancel _ _ _ _ _ _ _ hc hu,neg_zero]

theorem score_orthogonal (J : V → V → ℝ) (H : V → SpinSpace N) (E : Axes N)
    (f : V → ℝ) (i : V) : orthogonal J H E i (score J H E f i) := by
  intro g hg hp hq ho
  obtain ⟨h₁,h₂⟩ := blind_score J H E f i
  unfold blind at h₁ h₂ hp hq
  rw [← E.chartMean_sample ((continuous_score J H E f i).fun_mul hg)]
  simp only [Axes.sample,h₁,h₂,hp,hq]
  rw [E.chartMean_angle]
  simp only [angle_zero J H E f i hg ho,mul_zero,integral_zero,zero_div]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
