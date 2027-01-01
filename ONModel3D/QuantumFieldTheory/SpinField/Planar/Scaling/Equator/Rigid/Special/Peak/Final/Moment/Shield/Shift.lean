module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Shield.Ends
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeTranslation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Shift

/-! The reference graph and its longitudinal charges transform by the same translation. This applies to measurable representatives of a paid observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Shelter

open Filter MeasureTheory Real Critical NonGaussian Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Source.Cloud (leg)
open Source.Insertion (cov)
open scoped Classical
open StatisticalMechanics
open Equator.Quiet.Profile.Price (Charged mean)


variable {Ω D I J : Finset Site} {a v : Site → ℝ} {X Y : Observable} {M N ε : ℝ}
    {R d : ℕ} {t : Site}

open StatisticalMechanics.PhaseDiagram

def moved (t : Site) (a : Site → ℝ) (i : Site) : ℝ := a (-t+i)

theorem move_mem (t i : Site) : i ∈ move t I ↔ -t+i ∈ I := by
  simpa using (mem_move (Λ := I) t (-t+i))

theorem move_mono (t : Site) (h : I ⊆ D) : move t I ⊆ move t D :=
  fun i hi => (move_mem t i).mpr (h ((move_mem t i).mp hi))

theorem move_back (t : Site) (I : Finset Site) : move t (move (-t) I) = I := by
  ext i
  simp only [move_mem,neg_neg,add_neg_cancel_left]

theorem shift_back (t : Site) (X : Observable) : (X ∘ shift (-t)) ∘ shift t = X := by
  funext σ
  have hs : shift (-t) (shift t σ) = σ := by ext; simp [shift]
  simp only [Function.comp_apply,hs]

theorem move_weight (t : Site) (D : Finset Site) (a : Site → ℝ) :
    Price.weight (move t D) (moved t a) = Price.weight D a ∘ shift t := by
  funext σ
  simp only [Function.comp_apply,Price.weight,Gap.Screen.Positive.Exterior.signal,Pi.zero_apply,zero_mul,
    Finset.sum_const_zero,Real.exp_zero,mul_one]
  rw [Finset.sum_coe_sort (move t D) (fun x => moved t a x * (σ x).val 0),
    Finset.sum_coe_sort D (fun x => a x * (shift t σ x).val 0),move,Finset.sum_map]
  simp [moved,shift]

theorem integral_move (t : Site) (D : Finset Site) (hX : Measurable X) :
    (∫ σ, (X ∘ shift t) σ ∂(Gap.Report.freeLaw (move t D)).toMeasure) =
      ∫ σ, X σ ∂(Gap.Report.freeLaw D).toMeasure := by
  have h : translate t (Gap.Report.freeLaw (move t D)) = Gap.Report.freeLaw D :=
    XY.translate_free_volume betaChi t D (exterior 0)
  rw [← h]
  exact (integral_map (continuous_shift t).measurable.aemeasurable hX.aestronglyMeasurable).symm

theorem mean_move (t : Site) (D : Finset Site) (a : Site → ℝ) (hX : Measurable X) :
    mean (move t D) (moved t a) (X ∘ shift t) = mean D a X := by
  rw [Price.mean_eq,Price.mean_eq,Price.mass,Price.mass,move_weight]
  exact congrArg₂ (· / ·) (integral_move t D (hX.mul (Price.weight_bounded D a).1))
    (integral_move t D (Price.weight_bounded D a).1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Shelter
end
