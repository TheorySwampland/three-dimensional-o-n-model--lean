module

public import ONModel3D.StatisticalMechanics.CenterPlane.Geometry
public import ONModel3D.StatisticalMechanics.CenterPlane.Recovery
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! The diamond induction of center-plane/diamond.md, lines 28–36.
At the lower endpoint of each new bond the update leaves an exterior
density unchanged, including integrable measurable densities. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open MeasureTheory ProbabilityTheory Filter

variable {N : ℕ+} {β : ℝ} {μ ν : Measure (SpinConfiguration N)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {k l : Fin 3} {r : ℕ} {y : Site}

theorem recover_cap (hβ : 0 < β) (hkl : k ≠ l) (hu : AgreesOn μ ν (wedge k l r 1))
    (hμ : ∀ y : Site, 1 ≤ y k → |y l| + y k < (r : ℤ) → UpdatesAt β μ y)
    (hν : ∀ y : Site, 1 ≤ y k → |y l| + y k < (r : ℤ) → UpdatesAt β ν y) :
    AgreesOn μ ν (cap k l r) := by
  have h (n : ℕ) : AgreesOn μ ν (wedge k l r (n + 1)) := by
    induction n with
    | zero => exact hu
    | succ n ih =>
      apply recover_region hβ ih
      intro x hx hn
      obtain ⟨z, b, hb, hz, hi⟩ := wedge_step hkl (Nat.succ_pos n) hx hn
      have hp : 1 ≤ z k := by omega
      exact ⟨z, b, hb, hμ z hp hi, hν z hp hi⟩
  exact (h r).mono (wedge_mono (Nat.le_succ r))

omit [IsFiniteMeasure μ] in
private theorem integral_specification_at {F : SpinConfiguration N → ℝ}
    (hi : Integrable F (specification N β {y} ∘ₘ μ)) :
    (∫ τ, F τ ∂(specification N β {y} ∘ₘ μ)) =
      ∫ σ, ∫ τ, F τ ∂(updateLaw β {y} σ).toMeasure ∂μ := by
  rw [Measure.comp_eq_comp_const_apply] at hi ⊢
  exact Kernel.integral_comp hi

theorem UpdatesAt.specification_eq (hμ : UpdatesAt β μ y) :
    specification N β {y} ∘ₘ μ = μ := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  have hi : Integrable F.toContinuousMap (specification N β {y} ∘ₘ μ) :=
    F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he := integral_specification_at hi
  simp only [integral_updateLaw] at he
  exact he.trans (hμ F.toContinuousMap).symm

theorem UpdatesAt.withDensity (hμ : UpdatesAt β μ y) {w : SpinConfiguration N → ℝ}
    (hw : Measurable w) (hn : ∀ σ, 0 ≤ w σ) (hi : Integrable w μ)
    (hd : DependsOn w ({y}ᶜ)) :
    UpdatesAt β (μ.withDensity fun σ => ENNReal.ofReal (w σ)) y := by
  intro F
  have hF := hi.mul_bdd F.continuous.aestronglyMeasurable
    (Eventually.of_forall F.norm_coe_le_norm)
  have he := integral_specification_at (β := β) (y := y) (μ := μ)
    (F := fun τ => w τ * F τ) (by rw [hμ.specification_eq]; exact hF)
  rw [hμ.specification_eq] at he
  simp only [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ENNReal.toReal_ofReal (hn _),
    smul_eq_mul]
  refine he.trans (integral_congr_ae (Eventually.of_forall fun σ => ?_))
  have hfill (η : Pattern N {y}) : w (fillRegion {y} σ η) = w σ := by
    apply hd
    intro z hz
    rw [fillRegion, dite_eq_right (by simpa using hz)]
  dsimp only
  rw [← integral_updateLaw, updateLaw, volumeLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (f := fun τ => w τ * F τ) (continuous_fill _ _).measurable.aemeasurable
      (hw.mul F.continuous.measurable).aestronglyMeasurable,
    integral_map (continuous_fill _ _).measurable.aemeasurable F.continuous.aestronglyMeasurable]
  simp only [hfill, integral_const_mul]

theorem UpdatesAt.withDensity_of_bounded (hμ : UpdatesAt β μ y) {w : SpinConfiguration N → ℝ}
    (hw : Measurable w) {B : ℝ} (hb : ∀ σ, w σ ∈ Set.Icc 0 B)
    (hd : DependsOn w ({y}ᶜ)) :
    UpdatesAt β (μ.withDensity fun σ => ENNReal.ofReal (w σ)) y := by
  refine hμ.withDensity hw (fun σ => (hb σ).1) ?_ hd
  refine (integrable_const B).mono' hw.aestronglyMeasurable (Eventually.of_forall fun σ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hb σ).1]
  exact (hb σ).2

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
