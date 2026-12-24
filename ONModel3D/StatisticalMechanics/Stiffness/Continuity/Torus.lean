module

public import ONModel3D.StatisticalMechanics.Stiffness.Statement
public import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.Pi

/-! Characters of the period torus of lattice momenta. A density on the torus
is determined by its moments against the characters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open MeasureTheory
open scoped ComplexConjugate

/-- Momenta modulo the reciprocal lattice, in units of the period. -/
abbrev Torus : Type := UnitAddTorus (Fin 3)

/-- The invariant probability measure of the torus. -/
def haar : Measure Torus := Measure.pi fun _ => AddCircle.haarAddCircle

instance : IsProbabilityMeasure haar :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ => AddCircle.haarAddCircle))

instance : haar.IsAddLeftInvariant :=
  inferInstanceAs ((Measure.pi fun _ => AddCircle.haarAddCircle).IsAddLeftInvariant)

instance : haar.IsAddRightInvariant := IsAddLeftInvariant.isAddRightInvariant

/-- The character of a lattice displacement. -/
def wave (x : Site) (t : Torus) : ℂ := UnitAddTorus.mFourier x t

theorem continuous_wave (x : Site) : Continuous (wave x) := (UnitAddTorus.mFourier x).continuous

theorem wave_eq (x : Site) (t : Torus) : wave x t = ∏ i, fourier (x i) (t i) := rfl

theorem wave_add (x y : Site) (t : Torus) : wave (x + y) t = wave x t * wave y t :=
  UnitAddTorus.mFourier_add

theorem wave_neg (x : Site) (t : Torus) : wave (-x) t = conj (wave x t) :=
  UnitAddTorus.mFourier_neg

@[simp] theorem wave_zero (t : Torus) : wave 0 t = 1 := by
  rw [wave,UnitAddTorus.mFourier_zero]
  rfl

theorem wave_add_right (x : Site) (s t : Torus) : wave x (s + t) = wave x s * wave x t := by
  simp only [wave_eq,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.add_apply,fourier_apply,fourier_apply,fourier_apply,smul_add,AddCircle.toCircle_add,
    Circle.coe_mul]

@[simp] theorem wave_zero_right (x : Site) : wave x 0 = 1 := by
  simp [wave_eq]

theorem wave_neg_right (x : Site) (t : Torus) : wave x (-t) = conj (wave x t) := by
  simp only [wave_eq,map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.neg_apply,← fourier_neg,fourier_apply,fourier_apply,smul_neg,neg_smul]

@[simp] theorem norm_wave (x : Site) (t : Torus) : ‖wave x t‖ = 1 := by
  simp [wave_eq,fourier_apply]

theorem wave_mul_conj (x : Site) (t : Torus) : wave x t * conj (wave x t) = 1 := by
  rw [Complex.mul_conj',norm_wave]
  simp

theorem wave_sub_right (x : Site) (s t : Torus) :
    wave x (s - t) = wave x s * conj (wave x t) := by
  rw [sub_eq_add_neg,wave_add_right,wave_neg_right]

theorem wave_nsmul (n : ℕ) (x : Site) (t : Torus) : wave (n • x) t = wave x t ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul,wave_add,ih,pow_succ]

/-- Characters separate the points of the torus. -/
theorem eq_zero_of_wave {t : Torus} (h : ∀ i, wave (Pi.single i 1) t = 1) : t = 0 := by
  funext i
  have hi := h i
  rw [wave,UnitAddTorus.mFourier_single,fourier_one] at hi
  exact AddCircle.injective_toCircle one_ne_zero
    (by rw [Pi.zero_apply,AddCircle.toCircle_zero]; exact Subtype.ext hi)

theorem integral_wave (x : Site) : (∫ t, wave x t ∂haar) = if x = 0 then 1 else 0 := by
  split_ifs with h
  · subst x
    simp
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    unfold haar
    simp only [wave_eq]
    rw [integral_fintype_prod_eq_prod (fun i t => fourier (x i) t)]
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
        (fourier_add_half_inv_index hi (Fact.out : (0:ℝ) < 1)))

theorem integrable_wave_mul {G : Torus → ℂ} (hG : Integrable G haar) (x : Site) :
    Integrable (fun t => wave x t * G t) haar :=
  hG.bdd_mul (continuous_wave x).aestronglyMeasurable (.of_forall fun t => (norm_wave x t).le)

/-- A lattice kernel is the Fourier transform of an integrable density. -/
structure Density (c : Site → ℝ) (G : Torus → ℝ) : Prop where
  integrable : Integrable G haar
  value : ∀ x : Site, (∫ t, wave x t * (G t : ℂ) ∂haar) = c x

/-- The point mass at the origin has density one. -/
theorem density_one : Density (fun x => if x = 0 then 1 else 0) (fun _ => 1) where
  integrable := integrable_const _
  value x := by
    simp only [Complex.ofReal_one,mul_one,integral_wave]
    split_ifs <;> simp

namespace Density

variable {c : Site → ℝ} {G : Torus → ℝ}

theorem integral_eq (h : Density c G) : ∫ t, G t ∂haar = c 0 := by
  have hv := h.value 0
  simp only [wave_zero,one_mul] at hv
  exact_mod_cast hv

end Density
end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
