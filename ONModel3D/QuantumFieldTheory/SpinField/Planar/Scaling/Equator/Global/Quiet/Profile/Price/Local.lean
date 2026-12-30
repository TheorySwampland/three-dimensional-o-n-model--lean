module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Price.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The local partition estimate works in either direction of a
longitudinal perturbation. Turning the added field by pi compares
the negative exponential with the positive one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Price

open NonGaussian Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap Stress.Fixed.Gap.Screen Stress.Fixed.Gap.Screen.Positive

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {D : Finset Site} {a b : Site → ℝ}
    {s : ℕ} {B C : ℝ}

theorem mass_formula (o : ↥D) (a : Site → ℝ) :
    mass D a = Dose.Z (induced betaChi o D) a / Dose.Z (induced betaChi o D) 0 := by
  have hw : weight D a = weight D (Shield.part D a) := by
    funext σ
    simp [weight,Exterior.signal,Shield.part]
  have hh : mass D a = mass D (Shield.part D a) := by rw [mass,mass,hw]
  have hv : values D (Shield.part D a) = values D a := by
    funext i
    exact ite_eq_left i.property
  rw [hh,mass_ratio (a := Shield.part D a) o (fun _ hx => ite_eq_right hx),induced,Z_graph,
    Z_graph (first o) (last o) _ a,hv]

theorem mass_reverse (o : ↥D) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    mass D (a + -b) ≤ mass D (a+b) := by
  rw [mass_formula o,mass_formula o]
  refine div_le_div_of_nonneg_right ?_
    (Dose.Z_pos (first o) (last o) (XY.freeCoupling betaChi D D) 0).le
  have h := Plane.turnZ_le (first o) (last o)
    (XY.freeCoupling_nonneg NonGaussian.Threshold.betaChi_pos.le D D)
    (values_nonneg ha) (values_nonneg hb) Real.pi
  rw [Plane.turnZ,Plane.horizontal,Plane.vertical,Real.cos_pi,Real.sin_pi,
    zero_smul,neg_one_smul] at h
  rw [induced,Z_graph,Z_graph]
  exact h

structure Local (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ) (B C : ℝ) : Prop where
  positive : 0 < C
  both : ∀ (x : Site) (D : Finset Site) (a b : Site → ℝ), 0 ≤ a → 0 ≤ b →
    (∀ y ∈ move x (box (8*s)), a y ≤ B / Report.unit ν s) →
    (∀ y ∉ move x (box s), b y = 0) →
    (∀ y ∈ move x (box s), a y + b y ≤ B / Report.unit ν s) →
      mean D a (weight D b) ≤ C ∧ mean D a (weight D (-b)) ≤ C

theorem local_bound (hν : IsFreeBoundaryState betaChi ν) (hb : 0 ≤ B) :
    ∃ C > (0:ℝ), ∀ᶠ s : ℕ in atTop, Local ν s B C := by
  obtain ⟨C,hC,h⟩ := Dose.local_bound hν Current.bounded_twist hb
  refine ⟨max C 1,hC.trans_le (le_max_left ..),?_⟩
  filter_upwards [h] with s hs
  refine ⟨hC.trans_le (le_max_left ..),fun x D a b ha hb' h₁ h₂ h₃ => ?_⟩
  rw [Shield.mean_weight,Shield.mean_weight]
  rcases D.eq_empty_or_nonempty with he | ⟨i,hi⟩
  · subst D
    simp [mass,weight,Exterior.signal]
  let o : ↥D := ⟨i,hi⟩
  have hp := XY.freeCoupling_nonneg NonGaussian.Threshold.betaChi_pos.le D D
  have hh := (hs x D o _ hp le_rfl a ha h₁).2 b hb' h₂ h₃
  have hu : mass D (a+b) / mass D a ≤ max C 1 := by
    refine le_trans ?_ (le_max_left ..)
    rw [mass_formula o,mass_formula o,induced,div_div_div_cancel_right₀
      (Dose.Z_pos (first o) (last o) (XY.freeCoupling betaChi D D) 0).ne']
    exact (div_le_iff₀ (Dose.Z_pos ..)).mpr hh
  exact ⟨hu,(div_le_div_of_nonneg_right (mass_reverse o ha hb') (mass_pos D a).le).trans hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Price
end
