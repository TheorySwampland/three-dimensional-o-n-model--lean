module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Exterior.Signal
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! The price of a nonnegative longitudinal tilt decreases when a
region on which it vanishes is removed from the free graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Price

open NonGaussian MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap Stress.Fixed.Gap.Screen Stress.Fixed.Gap.Screen.Positive.Exterior

variable {D E : Finset Site} {a : Site → ℝ} {H : Observable} {M : ℝ}

def weight (D : Finset Site) (a : Site → ℝ) : Observable := signal D a 0

def mass (D : Finset Site) (a : Site → ℝ) : ℝ :=
  ∫ σ, weight D a σ ∂(Report.freeLaw D).toMeasure

def mean (D : Finset Site) (a : Site → ℝ) (H : Observable) : ℝ :=
  Pressure.tilted (Report.freeLaw D) (weight D a) H

theorem weight_pos (D : Finset Site) (a : Site → ℝ) (σ : SpinConfiguration 2) :
    0 < weight D a σ := signal_pos _ _ _ _

theorem weight_bounded (D : Finset Site) (a : Site → ℝ) :
    IsBoundedObservable (weight D a) := .of_continuous (continuous_signal ..)

theorem weight_support (D : Finset Site) (hs : ∀ x ∉ E, a x = 0) :
    DependsOn (weight D a) (E : Set Site) :=
  signal_support D (fun x hx => ⟨hs x hx,rfl⟩)

theorem weight_eq (h : E ⊆ D) (hs : ∀ x ∉ E, a x = 0) :
    weight E a = weight D a := by
  funext σ
  simp only [weight,signal,Pi.zero_apply,zero_mul,Finset.sum_const_zero,Real.exp_zero,mul_one]
  rw [Finset.sum_coe_sort E (fun x => a x * (σ x).val 0),
    Finset.sum_coe_sort D (fun x => a x * (σ x).val 0)]
  exact congrArg Real.exp (Finset.sum_subset h fun x _ hx => by rw [hs x hx,zero_mul])

theorem mass_pos (D : Finset Site) (a : Site → ℝ) : 0 < mass D a := by
  rw [mass,integral_pos_iff_support_of_nonneg (fun σ => (weight_pos D a σ).le)
    ((weight_bounded D a).integrable _),
    show Function.support (weight D a) = Set.univ from
      Set.eq_univ_of_forall fun σ => (weight_pos D a σ).ne']
  simp

private theorem price_eq (o : ↥D) (h : E ⊆ D) (hs : ∀ x ∉ E, a x = 0) :
    price (induced betaChi o E) a 0 = mass E a := by
  rw [mass,weight_eq h hs]
  exact price_integral o h (weight_support D hs)

theorem mass_le (h : E ⊆ D) (ha : 0 ≤ a) (hs : ∀ x ∉ E, a x = 0) :
    mass E a ≤ mass D a := by
  rcases D.eq_empty_or_nonempty with hd | ⟨o,ho⟩
  · subst D
    rw [Finset.subset_empty.mp h]
  let i : ↥D := ⟨o,ho⟩
  have hs' : ∀ x ∉ D, a x = 0 := fun x hx => hs x (fun he => hx (h he))
  rw [← price_eq i h hs,← price_eq i (Finset.Subset.refl _) hs']
  have hp := NonGaussian.Threshold.betaChi_pos.le
  have he : Dose.Z (induced betaChi i D) (a+0) ≤
      1 * ∫ z, Positive.tilt (induced betaChi i D) a 0 z ∂XY.product ↥D := by
    simp [Dose.Z,Positive.tilt]
  simpa only [one_mul,induced] using price_le (first i) (last i)
    (XY.freeCoupling_nonneg hp E D) (XY.freeCoupling_le hp le_rfl h) ha le_rfl he

theorem mean_eq (D : Finset Site) (a : Site → ℝ) (H : Observable) :
    mean D a H = (∫ σ, H σ * weight D a σ ∂(Report.freeLaw D).toMeasure) / mass D a := rfl

theorem mean_abs_le (D : Finset Site) (a : Site → ℝ)
    (hb : IsBoundedObservable H) (hu : ∀ σ, |H σ| ≤ M) :
    mean D a (fun σ => |H σ|) ≤ M := by
  rw [mean_eq,div_le_iff₀ (mass_pos D a),mass,← integral_const_mul]
  obtain ⟨c,hc⟩ := hb.2
  have hh : IsBoundedObservable (fun σ => |H σ|) :=
    ⟨hb.1.abs,c,fun σ => (abs_abs _).le.trans (hc σ)⟩
  exact integral_mono ((hh.mul (weight_bounded D a)).integrable _)
    (((weight_bounded D a).integrable _).const_mul M)
    (fun σ => mul_le_mul_of_nonneg_right (hu σ) (weight_pos D a σ).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Price
end
