module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CouplingOrder
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.AmplitudeFKG
public import Mathlib.Analysis.Real.Sqrt

/-! Squared amplitudes for two complementary coordinate blocks.
On a bond, the product of the endpoint lengths has increasing
differences. Complementing all amplitudes reverses both lattice
operations and thus preserves the partition inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AxialComparison

open MeasureTheory
open scoped unitInterval

variable {V E : Type}

def otherBlock (u : V → I) : V → I := unitInterval.symm ∘ u

theorem continuous_otherBlock : Continuous (otherBlock (V := V)) :=
  continuous_pi fun i => unitInterval.continuous_symm.comp (continuous_apply i)

theorem antitone_otherBlock : Antitone (otherBlock (V := V)) :=
  fun _ _ h i => unitInterval.symm_le_symm.mpr (h i)

theorem otherBlock_inf (u v : V → I) : otherBlock (u ⊓ v) = otherBlock u ⊔ otherBlock v := by
  have h : Antitone unitInterval.symm := fun _ _ h => unitInterval.symm_le_symm.mpr h
  exact funext fun i => h.map_inf (u i) (v i)

theorem otherBlock_sup (u v : V → I) : otherBlock (u ⊔ v) = otherBlock u ⊓ otherBlock v := by
  have h : Antitone unitInterval.symm := fun _ _ h => unitInterval.symm_le_symm.mpr h
  exact funext fun i => h.map_sup (u i) (v i)

def radius (u : V → I) (i : V) : ℝ := Real.sqrt (u i).val

theorem radius_nonneg (u : V → I) (i : V) : 0 ≤ radius u i := Real.sqrt_nonneg _

theorem continuous_radius (i : V) : Continuous fun u : V → I => radius u i :=
  (continuous_subtypeVal.comp (continuous_apply i)).sqrt

theorem radius_mono : Monotone (radius (V := V)) :=
  fun _ _ h i => Real.sqrt_le_sqrt (h i)

def bondStrength (x y : E → V) (J : E → ℝ) (u : V → I) (e : E) : ℝ :=
  J e * (radius u (x e) * radius u (y e))

variable (x y : E → V) {J : E → ℝ}

theorem continuous_bondStrength (J : E → ℝ) : Continuous (bondStrength x y J) :=
  continuous_pi fun e => continuous_const.mul
    ((continuous_radius (x e)).mul (continuous_radius (y e)))

theorem bondStrength_nonneg (hJ : 0 ≤ J) (u : V → I) : 0 ≤ bondStrength x y J u :=
  fun e => mul_nonneg (hJ e) (mul_nonneg (radius_nonneg _ _) (radius_nonneg _ _))

theorem monotone_bondStrength (hJ : 0 ≤ J) : Monotone (bondStrength x y J) :=
  fun _ _ h e => mul_le_mul_of_nonneg_left
    (mul_le_mul (radius_mono h _) (radius_mono h _) (radius_nonneg _ _) (radius_nonneg _ _)) (hJ e)

private theorem root_product_lattice (a b c d : I) :
    Real.sqrt a.val * Real.sqrt b.val + Real.sqrt c.val * Real.sqrt d.val ≤
      Real.sqrt (a ⊓ c).val * Real.sqrt (b ⊓ d).val +
        Real.sqrt (a ⊔ c).val * Real.sqrt (b ⊔ d).val := by
  rcases le_total a c with hac | hac <;> rcases le_total b d with hbd | hbd
  · rw [inf_eq_left.mpr hac,sup_eq_right.mpr hac,inf_eq_left.mpr hbd,sup_eq_right.mpr hbd]
  · rw [inf_eq_left.mpr hac,sup_eq_right.mpr hac,inf_eq_right.mpr hbd,sup_eq_left.mpr hbd]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hac))
      (sub_nonneg.mpr (Real.sqrt_le_sqrt hbd))]
  · rw [inf_eq_right.mpr hac,sup_eq_left.mpr hac,inf_eq_left.mpr hbd,sup_eq_right.mpr hbd]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hac))
      (sub_nonneg.mpr (Real.sqrt_le_sqrt hbd))]
  · rw [inf_eq_right.mpr hac,sup_eq_left.mpr hac,inf_eq_right.mpr hbd,sup_eq_left.mpr hbd,add_comm]

theorem bondStrength_lattice (hJ : 0 ≤ J) (u v : V → I) :
    bondStrength x y J u - bondStrength x y J (u ⊓ v) ≤
      bondStrength x y J (u ⊔ v) - bondStrength x y J v := by
  intro e
  simp only [Pi.sub_apply,bondStrength,← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (hJ e)
  simp only [radius,Pi.inf_apply,Pi.sup_apply]
  linarith only [root_product_lattice (u (x e)) (u (y e)) (v (x e)) (v (y e))]

structure BlockPartition (Z : (V → I) → ℝ) : Prop where
  continuous : Continuous Z
  pos : ∀ u, 0 < Z u
  lattice : ∀ u v, Z u * Z v ≤ Z (u ⊓ v) * Z (u ⊔ v)

theorem BlockPartition.combine {P Q : (V → I) → ℝ} (hp : BlockPartition P)
    (hq : BlockPartition Q) : BlockPartition (fun u => P u * Q (otherBlock u)) := by
  refine ⟨hp.continuous.mul (hq.continuous.comp continuous_otherBlock),
    fun u => mul_pos (hp.pos u) (hq.pos _),?_⟩
  intro u v
  rw [mul_mul_mul_comm,mul_mul_mul_comm (P (u ⊓ v)),otherBlock_inf,otherBlock_sup,
    mul_comm (Q (_ ⊔ _))]
  exact mul_le_mul (hp.lattice _ _) (hq.lattice _ _)
    (mul_nonneg (hq.pos _).le (hq.pos _).le) (mul_nonneg (hp.pos _).le (hp.pos _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AxialComparison
end
