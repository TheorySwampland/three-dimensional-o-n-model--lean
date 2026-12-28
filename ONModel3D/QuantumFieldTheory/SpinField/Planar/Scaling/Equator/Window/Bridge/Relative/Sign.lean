module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative.White
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Evidence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Law

/-! Keep each magnetic reply fixed while integrating against the
Gaussian table. Its likelihood reads only the additional exact angles.
Averaging the replies afterwards restores the ordinary white law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative

open MeasureTheory StatisticalMechanics Finset
open NonGaussian (betaChi)
open Ramp Ramp.Budget.Trial
open Ramp.Budget.Trial.Magnetic (Sample Tag On fill)
open Ramp.Budget.Trial.Substitute (Frame Screen)
open Stress.Fixed.Construction.Displacement.Report
open StatisticalMechanics.LayerBridge.Exterior (read)

variable {ν : Ramp.Channel.State} {X : ℝ} {U J P Z V : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {f : Ramp.Channel.Field → ℝ} {T : ℝ}

open StatisticalMechanics.PhaseDiagram
open NonGaussian.Bridge.Prediction (coord coord_cont)

theorem sign_integral (ν : Ramp.Channel.State) (X : ℝ) (A : Finset Tag)
    {g : Sample → ℝ} (hg : Measurable g) (hb : ∀ p, |g p| ≤ 1) :
    (∫ p, g p ∂Magnetic.law ν X A) =
      ∫ b, ∫ w, Magnetic.factor A (w,b) * g (w,b) ∂White.law ν X ∂Magnetic.bits := by
  have hi : Integrable (fun p => Magnetic.factor A p * g p)
      ((White.law ν X).prod Magnetic.bits) := by
    refine Integrable.of_bound ((Magnetic.measurable_factor A).mul hg).aestronglyMeasurable
      ((3/2:ℝ)^A.card) (.of_forall fun p => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Magnetic.factor_pos A p)]
    exact (mul_le_of_le_one_right (Magnetic.factor_pos A p).le (hb _)).trans
      (Magnetic.factor_bounds A p).2
  rw [Magnetic.law,integral_withDensity_eq_integral_toReal_smul
    (Magnetic.measurable_factor A).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_prod_symm _ hi]
  simp only [ENNReal.toReal_ofReal (Magnetic.factor_pos _ _).le,smul_eq_mul]

variable {Λ S : Finset Site} {K : Type} [Fintype K] {B : Bridge.Channel ↥Λ K}
    (l : Layout B X D) (σ : SpinConfiguration 2) (i : Fin 2) (x : ↥Λ)

local notation "μ" => volumeLaw betaChi Λ 0 σ

theorem signed_test (hs : S ⊆ Λ) (ha : ∀ j ∈ A, j.2.1 ⊆ S)
    {m : Sample → ℝ} (hm : Measurable m) (hb : ∀ p, |m p| ≤ 1)
    (hc : ∀ y b, Continuous fun ξ => m ((ξ,y),b))
    (ho : On S D A m) :
    (∫ p, m p * coord i x.val p.1.1 ∂Magnetic.law μ X A) =
      ∫ p, m p * projected l S i x p.1 ∂Magnetic.law μ X A := by
  have hf : Measurable (fun p : Sample => m p * coord i x.val p.1.1) :=
    hm.mul ((coord_cont i x.val).measurable.comp measurable_fst.fst)
  have hg : Measurable (fun p : Sample => m p * projected l S i x p.1) :=
    hm.mul ((projected_measurable l S i x).comp measurable_fst)
  rw [sign_integral μ X A hf (fun p => by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Bridge.Channel.coord_bound ..)).trans (hb _)),
    sign_integral μ X A hg (fun p => by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (projected_bound ..)).trans (hb _))]
  refine integral_congr_ae (ae_of_all _ fun b => ?_)
  let u := fun w : White.Sample => Magnetic.factor A (w,b) * m (w,b)
  have hu : White.On S D u := by
    intro p q h₁ h₂
    exact congrArg₂ (· * ·) (Magnetic.factor_on ha h₁ (fun _ _ => rfl))
      (ho _ _ h₁ h₂ (fun _ _ => rfl))
  have hv : Measurable u :=
    ((Magnetic.measurable_factor A).mul hm).comp measurable_prodMk_right
  have hw (y) : Continuous fun ξ => u (ξ,y) :=
    (Magnetic.continuous_factor A ((XY.aligned,y),b)).mul (hc y b)
  have hB (w) : |u w| ≤ (3/2:ℝ)^A.card := by
    unfold u
    rw [abs_mul,abs_of_pos (Magnetic.factor_pos _ _)]
    exact (mul_le_of_le_one_right (Magnetic.factor_pos _ _).le (hb _)).trans
      (Magnetic.factor_bounds ..).2
  simp only [← mul_assoc]
  exact projected_test l σ S i x hs hu hv hw hB

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative
