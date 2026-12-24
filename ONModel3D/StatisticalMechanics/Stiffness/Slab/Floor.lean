module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Level

/-! On a fixed section, the curvature per site of long prisms in a field is at most
the normalized pressure increase at zero field up to the field divided by the
square of the angle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open MeasureTheory PhaseDiagram LeeYang Filter
open FixedCenter.Large (prismMap uniform twist rate curvature)
open FixedCenter.Large.Charge (plane layerKernel cycle tendsto_log_cycle)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β h t : ℝ} {M : ℕ} [NeZero M]


/-- The curvature of the constant rotation of a prism in a homogeneous field. -/
def fieldCurvature (β : ℝ) (i j : Fin N) (h : ℝ) (L M : ℕ) [NeZero L] [NeZero M] : ℝ :=
  curvature Prod.fst (FixedCenter.Large.target (prismMap L M)) (fun _ => β) i j
    (act i Prod.fst (FixedCenter.Large.target (prismMap L M)) (fun _ => β) (fun _ => h)) uniform

theorem curvature_scale {I E : Type} [Fintype I] [Fintype E] (u v : E → I) (J : E → ℝ)
    (H : (I → Spin N) → ℝ) (t : ℝ) (a : E → ℝ) :
    curvature u v J i j H (fun e => t * a e) = t^2 * curvature u v J i j H a := by
  have h1 : FixedCenter.Large.cost (N := N) u v J i j (fun e => t * a e) =
      fun σ => t^2 * FixedCenter.Large.cost u v J i j a σ := by
    funext σ
    simp only [FixedCenter.Large.cost, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  have h2 (σ : I → Spin N) : (FixedCenter.Large.flow u v J i j (fun e => t * a e) σ)^2 =
      t^2 * (FixedCenter.Large.flow u v J i j a σ)^2 := by
    rw [← mul_pow, FixedCenter.Large.flow, FixedCenter.Large.flow, Finset.mul_sum]
    exact congrArg (· ^ 2) (Finset.sum_congr rfl fun e _ => by ring)
  simp only [curvature, h1, h2, LayerBridge.Capacity.mean_const_mul]
  ring

theorem half_fieldCurvature_le (hβ : 0 ≤ β) (hij : i ≠ j) (hh : 0 ≤ h) (t : ℝ) (m : ℕ) :
    t^2 / 2 * fieldCurvature β i j h (m+2) M ≤
      Real.log (cycle (prior (Plate M) N) (layerKernel β (fun _ => (plane hij).turn) (fun _ => t)
        (fieldPotential β i h M)) m) -
      Real.log (cycle (prior (Plate M) N) (layerKernel β (fun _ => (plane hij).turn) 0
        (fieldPotential β i h M)) m) := by
  let H := act (N := N) i Prod.fst (FixedCenter.Large.target (prismMap (m+2) M)) (fun _ => β)
    (fun _ => h)
  let c (t : ℝ) := cycle (prior (Plate M) N) (layerKernel β (fun _ => (plane hij).turn)
    (fun _ => t) (fieldPotential β i h M)) m
  have hc (t : ℝ) : 0 < c t := FixedCenter.Large.Charge.cycle_pos hβ _ _ _ _
  have hH : Continuous H := continuous_act _ _ _ _ _
  have h0 : partition H = c 0 := by
    have h1 := integral_field_prism (N := N) (M := M) (h := h) hβ hij m 0
    have h2 (σ : ZMod (m+2) × Plate M → Spin N) :
        twist Prod.fst (FixedCenter.Large.target (prismMap (m+2) M)) (fun _ => β) i j
          (fun e => 0 * uniform e) σ = 0 := by simp [twist]
    simp only [h2, Complex.exp_zero, one_mul] at h1
    rw [integral_complex_ofReal] at h1
    exact Complex.ofReal_injective h1
  have h1 : mean H (fun σ => (Complex.exp (twist Prod.fst (FixedCenter.Large.target
      (prismMap (m+2) M)) (fun _ => β) i j (fun e => t * uniform e) σ)).re) = c t / c 0 := by
    rw [mean, h0]
    refine congrArg (· / _) ?_
    have h2 := congrArg Complex.re (integral_field_prism (N := N) (M := M) (h := h) hβ hij m t)
    have hcont : Continuous fun σ : ZMod (m+2) × Plate M → Spin N =>
        Complex.exp (twist Prod.fst (FixedCenter.Large.target (prismMap (m+2) M)) (fun _ => β) i j
          (fun e => t * uniform e) σ) * (Real.exp (H σ) : ℂ) :=
      (FixedCenter.Large.Plane.continuous_twist _).cexp.mul
        (Complex.continuous_ofReal.comp hH.rexp)
    refine Eq.trans ?_ (h2.trans (Complex.ofReal_re _))
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun σ => ?_)) (integral_re
      (hcont.integrable_of_hasCompactSupport (.of_compactSpace _)))
    exact (Complex.re_mul_ofReal _ _).symm
  have h3 := exp_curvature_le (N := N) (u := Prod.fst)
    (v := FixedCenter.Large.target (prismMap (m+2) M)) (J := fun _ => β) (w := fun _ => h)
    hij (fun _ => hβ) (fun _ => hh) (fun e => t * uniform e)
  rw [h1, curvature_scale] at h3
  have h4 := Real.log_le_log (Real.exp_pos _) h3
  rw [Real.log_exp, Real.log_div (hc t).ne' (hc 0).ne'] at h4
  refine le_trans (le_of_eq ?_) h4
  rw [fieldCurvature]
  ring

/-- The curvature per site of long prisms. -/
theorem eventually_fieldCurvature_le (hβ : 0 ≤ β) (hij : i ≠ j) (hh : 0 ≤ h) (ht : 0 < t) (M : ℕ)
    [NeZero M] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, fieldCurvature β i j h (m+2) M / (((m:ℝ) + 2) * (M:ℝ)^2) ≤
      rate β i j M t + 4 * h / t^2 + ε := by
  have hM : (0:ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have h1 := tendsto_log_cycle hβ (fun _ : Plate M => (plane hij).turn) (fun _ => t)
    (fieldPotential β i h M)
  have h0 := tendsto_log_cycle hβ (fun _ : Plate M => (plane hij).turn) 0 (fieldPotential β i h M)
  have hδ : 0 < ε * (t^2 / 2 * (M:ℝ)^2) := by positivity
  have hlev := log_level_field_le (N := N) (M := M) (i := i) hβ hij hh ht.ne'
  filter_upwards [(h1.sub h0).eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ))] with m hm
  have hm0 : (0:ℝ) < (m:ℝ) + 2 := by positivity
  rw [← sub_div, div_lt_iff₀ hm0] at hm
  have h2 := (half_fieldCurvature_le (N := N) (M := M) hβ hij hh t m).trans hm.le
  rw [div_le_iff₀ (by positivity)]
  have h3 := mul_le_mul_of_nonneg_right (add_le_add_left hlev (ε * (t^2 / 2 * (M:ℝ)^2))) hm0.le
  have h4 : (rate β i j M t + 4 * h / t^2 + ε) * (((m:ℝ) + 2) * (M:ℝ)^2) =
      (t^2 / 2)⁻¹ * ((t^2 / 2 * (M:ℝ)^2 * rate β i j M t + 2 * (h * (M:ℝ)^2) +
        ε * (t^2 / 2 * (M:ℝ)^2)) * ((m:ℝ) + 2)) := by
    field_simp
    ring
  rw [h4]
  have h5 := mul_le_mul_of_nonneg_left (h2.trans h3) (show 0 ≤ (t^2 / 2)⁻¹ by positivity)
  refine le_of_eq_of_le ?_ h5
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
