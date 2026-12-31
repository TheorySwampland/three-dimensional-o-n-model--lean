module

public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Source
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Path
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Transfer

/-! The unnormalized path integral extends continuously to fields
with vanishing conditional mean. Normalization is needed only on the
event where the mean exceeds the prescribed threshold. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion

open MeasureTheory QuantumFieldTheory.SpinField.Critical
open FixedCenter.Large.Wick (path_nonneg)
open Sign

variable {I : Type} {N : ℕ+}

theorem coord_mem (b : Fin N) (σ : I → Spin N) :
    (fun i => |(σ i).val b|) ∈ Set.Icc (0 : I → ℝ) 1 :=
  ⟨fun _ => abs_nonneg _,fun i => Activation.abs_coord_le b (σ i)⟩

theorem axis_mem (σ : I → Spin N) : |axis σ| ∈ Set.Icc (0 : I → ℝ) 1 :=
  coord_mem 0 σ

theorem continuous_coord (b : Fin N) : Continuous (fun (σ : I → Spin N) i => |(σ i).val b|) :=
  continuous_pi fun i => ((EuclideanSpace.proj b).continuous.comp
    (continuous_subtypeVal.comp (continuous_apply i))).abs

theorem continuous_abs_axis : Continuous (fun σ : I → Spin N => |axis σ|) :=
  continuous_coord 0

variable [AddCommGroup I] [Fintype I] [DecidableEq I]
    {β h : ℝ} {p : Site →+ I} {j : I} {F : (I → ℝ) → ℝ}

theorem continuous_charge (hF : Continuous F) : Continuous (charge β p h j F) :=
  (continuous_trial hF).div continuous_mass (fun x => (mass_pos x).ne')

theorem charge_nonneg (hβ : 0 ≤ β) (hh : 0 ≤ h) (hF : ∀ x, 0 ≤ F x) (a : I → ℝ) :
    0 ≤ charge β p h j F a :=
  div_nonneg (path_nonneg (interaction_nonneg hβ p)
    (fun _ y => mul_nonneg (mul_nonneg hh (mass_pos y).le) (hF y)) _ _) (mass_pos _).le

theorem field_pos {σ : I → Spin N} (hj : 0 < Sign.field β p h σ j) :
    0 < first (interaction β p) (fun _ => h) j |axis σ| := by
  rw [first_abs]
  exact (div_pos_iff_of_pos_right (mass_pos (axis σ))).mp hj

theorem charge_eq {σ : I → Spin N} (hj : 0 < Sign.field β p h σ j) (F : (I → ℝ) → ℝ) :
    charge β p h j F |axis σ| =
      Sign.field β p h σ j * trial (interaction β p) (fun _ => h) |axis σ| j F := by
  have he : Sign.field β p h σ j = m (interaction β p) (fun _ => h) |axis σ| j := by
    rw [m_abs,Sign.field]
  rw [he,charge,m,trial,div_mul_div_comm,mul_comm (first ..),mul_div_mul_right _ _ (field_pos hj).ne']

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion
