module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Carry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Envelope
import ONModel3D.StatisticalMechanics.Stiffness.Predict.Polar

/-! Use the finite stereographic measure of exponent two on every
mobile leg. The inverse density can be absorbed in the applied
source, independently of how far its cutoff has moved. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open scoped Topology ENNReal
open Equator.Quiet.Sphere (weight weight_pos weight_le weight_integrable smooth_weight)

def density := Equator.Quiet.Sphere.weight 2

theorem positive (x : Point 2) : 0 < density x := Equator.Quiet.Sphere.weight_pos _ _

theorem unit (x : Point 2) : density x ≤ 1 := Equator.Quiet.Sphere.weight_le (by norm_num : (0:ℝ) ≤ 2) _

theorem smooth : Continuous density := (smooth_weight 2).continuous

def law : Measure (Point 2) := volume.withDensity (fun x => ENNReal.ofReal (density x))

instance : IsFiniteMeasure law :=
  isFiniteMeasure_withDensity (weight_integrable (by norm_num : (3/2:ℝ) < 2)).lintegral_lt_top.ne

theorem law_le : law ≤ volume := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [law,withDensity_apply _ hs]
  refine (lintegral_mono (g := fun _ => 1) fun x => ENNReal.ofReal_le_one.mpr (unit x)).trans_eq ?_
  rw [lintegral_const, one_mul, Measure.restrict_apply_univ]

def points (n : ℕ) : Measure (Config 2 n) := Measure.pi (fun _ => law)

instance (n : ℕ) : IsFiniteMeasure (points n) := by
  unfold points
  infer_instance

def product {n : ℕ} (x : Config 2 n) := ∏ i, density (x i)

theorem product_pos {n : ℕ} (x : Config 2 n) : 0 < product x :=
  Finset.prod_pos fun _ _ => positive _

theorem product_measurable (n : ℕ) : Measurable (product (n := n)) :=
  Finset.measurable_prod _ fun i _ => smooth.measurable.comp (measurable_pi_apply i)

theorem points_eq (n : ℕ) :
    points n = volume.withDensity (fun x => ENNReal.ofReal (product x)) := by
  have he : (fun x : Config 2 n => ENNReal.ofReal (product x)) =
      (fun x => ∏ i, ENNReal.ofReal (density (x i))) :=
    funext fun x => ENNReal.ofReal_prod_of_nonneg fun i _ => (positive (x i)).le
  rw [he]
  let _ : SigmaFinite (volume.withDensity (fun x => ENNReal.ofReal (density x))) :=
    inferInstanceAs (SigmaFinite law)
  exact StatisticalMechanics.Stiffness.Predict.pi_withDensity
    (X := fun _ : Fin n => Point 2) (μ := fun _ => volume)
    (f := fun _ x => ENNReal.ofReal (density x)) fun _ => smooth.measurable.ennreal_ofReal

theorem points_ac (n : ℕ) : points n ≪ volume := by
  rw [points_eq]
  exact withDensity_absolutelyContinuous _ _

variable {n : ℕ} {H G : Config 2 n → ℝ}

theorem transfer (h : ∀ x, product x * G x = H x) :
    (∫ x, G x ∂points n) = ∫ x, H x := by
  rw [points_eq,integral_withDensity_eq_integral_toReal_smul
    (product_measurable n).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun x => by
    simp only [ENNReal.toReal_ofReal (product_pos x).le,smul_eq_mul,h])

theorem integrable (h : ∀ x, product x * G x = H x)
    (hi : Integrable G (points n)) : Integrable H := by
  rw [points_eq,integrable_withDensity_iff (product_measurable n).ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
  exact hi.congr (.of_forall fun x => by
    simp only [ENNReal.toReal_ofReal (product_pos x).le]; simpa only [mul_comm] using h x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay
end
