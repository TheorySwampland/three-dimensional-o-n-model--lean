module

public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Pairing

/-! A one-parameter family of plane observables mixes the half divergence with
one transverse spin. The Ward identity turns the mixed term of its reflected
form into a negative point mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward

open MeasureTheory
open scoped InnerProductSpace
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

/-- Half divergence plus a multiple of one spin component. -/
def probe (β : ℝ) (T : SpinSpace N →L[ℝ] SpinSpace N) (u : SpinSpace N) (r : ℝ)
    (x : Site) (σ : SpinConfiguration N) : ℝ :=
  half β T x σ + r * ⟪u,(σ x).val⟫_ℝ

/-- The kernel of the reflected form on probes. -/
def planeKernel (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N))
    (T : SpinSpace N →L[ℝ] SpinSpace N) (u : SpinSpace N) (r : ℝ) (x : Site) : ℝ :=
  layerKernel β ν T x + contactKernel β ν T x -
      (r * ⟪u,T (magnetization ν)⟫_ℝ) * (if x = 0 then 1 else 0) +
    r ^ 2 * ∫ σ, ⟪u,(σ 0).val⟫_ℝ * ⟪u,(σ x).val⟫_ℝ ∂ν.toMeasure

theorem continuous_component (u : SpinSpace N) (x : Site) :
    Continuous fun σ : SpinConfiguration N => ⟪u,(σ x).val⟫_ℝ :=
  continuous_const.inner (continuous_site x)

theorem continuous_probe (u : SpinSpace N) (r : ℝ) (x : Site) :
    Continuous (probe β T u r x) :=
  (continuous_half x).add (continuous_const.mul (continuous_component u x))

theorem probe_mirror (hT : T.adjoint = -T) (u : SpinSpace N) (r : ℝ) (x : Fin 2 → ℤ)
    (σ : SpinConfiguration N) :
    probe β T u r (lift x) (σ ∘ mirror) = image β T (lift x) σ + r * ⟪u,(σ (lift x)).val⟫_ℝ := by
  rw [probe,half_mirror hT,Function.comp_apply,mirror_lift]

/-- Reflection symmetry assigns half of the Ward contact to each side. -/
theorem integral_half_spin (hr : IsReflectionPositiveState ν.toMeasure)
    (hg : IsGibbsState β ν) (hT : T.adjoint = -T) (u : SpinSpace N) (x y : Fin 2 → ℤ) :
    (∫ σ, half β T (lift x) σ * ⟪u,(σ (lift y)).val⟫_ℝ ∂ν.toMeasure) =
        -(⟪u,T (magnetization ν)⟫_ℝ * (if x = y then 1 else 0)) / 2 ∧
      (∫ σ, image β T (lift x) σ * ⟪u,(σ (lift y)).val⟫_ℝ ∂ν.toMeasure) =
        -(⟪u,T (magnetization ν)⟫_ℝ * (if x = y then 1 else 0)) / 2 := by
  have hi := integral_mirror hr
    (F := fun σ => half β T (lift x) σ * ⟪u,(σ (lift y)).val⟫_ℝ)
    ((continuous_half (lift x)).mul (continuous_component u (lift y)))
  simp only [half_mirror hT,Function.comp_apply,mirror_lift] at hi
  have hs := divergence_spin hr.stationary hg hT u (lift x) (lift y)
  simp only [← half_add_image,add_mul] at hs
  rw [integral_add (integrable_product (continuous_half _) (continuous_component u _))
    (integrable_product (continuous_image _) (continuous_component u _)),hi] at hs
  have he : lift x = lift y ↔ x = y := by
    rw [← sub_eq_zero,← lift_sub,lift_eq_zero,sub_eq_zero]
  simp only [he] at hs
  rw [hi]
  split_ifs at hs ⊢ <;> constructor <;> linarith only [hs]

theorem probe_shift (u : SpinSpace N) (r : ℝ) (a x : Site) (σ : SpinConfiguration N) :
    probe β T u r x (fun y => σ (a + y)) = probe β T u r (a + x) σ := by
  simp only [probe,half,current_shift,add_sub_assoc]

theorem integral_probe (hr : IsReflectionPositiveState ν.toMeasure)
    (hg : IsGibbsState β ν) (hT : T.adjoint = -T) (u : SpinSpace N) (r : ℝ) (x : Fin 2 → ℤ) :
    (∫ σ, probe β T u r (lift 0) σ * probe β T u r (lift x) (σ ∘ mirror) ∂ν.toMeasure) =
      planeKernel β ν T u r (lift x) := by
  have h1 := integrable_product (ν := ν) (continuous_half (β := β) (T := T) (lift 0))
    (continuous_image (β := β) (T := T) (lift x))
  have h2 := integrable_product (ν := ν) (continuous_half (β := β) (T := T) (lift 0))
    (continuous_component u (lift x))
  have h3 := integrable_product (ν := ν) (continuous_image (β := β) (T := T) (lift x))
    (continuous_component u (lift 0))
  have h4 := integrable_product (ν := ν) (continuous_component u (lift 0))
    (continuous_component u (lift x))
  have he (σ : SpinConfiguration N) :
      probe β T u r (lift 0) σ * probe β T u r (lift x) (σ ∘ mirror) =
        half β T (lift 0) σ * image β T (lift x) σ +
          r * (half β T (lift 0) σ * ⟪u,(σ (lift x)).val⟫_ℝ) +
          r * (image β T (lift x) σ * ⟪u,(σ (lift 0)).val⟫_ℝ) +
          r ^ 2 * (⟪u,(σ (lift 0)).val⟫_ℝ * ⟪u,(σ (lift x)).val⟫_ℝ) := by
    rw [probe_mirror hT,probe]
    ring
  simp only [he]
  refine (integral_add ((h1.add (h2.const_mul r)).add (h3.const_mul r))
    (h4.const_mul (r^2))).trans ?_
  refine (congrArg (· + _) ((integral_add (h1.add (h2.const_mul r)) (h3.const_mul r)).trans
    (congrArg (· + _) (integral_add h1 (h2.const_mul r))))).trans ?_
  rw [integral_const_mul,integral_const_mul,integral_const_mul,
    (integral_half_spin hr hg hT u 0 x).1,(integral_half_spin hr hg hT u x 0).2,lift_zero,
    integral_half_image hr.stationary hg hT (show lift x 0 = 0 from rfl),planeKernel]
  simp only [lift_eq_zero,eq_comm (a := (0 : Fin 2 → ℤ))]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward
end
