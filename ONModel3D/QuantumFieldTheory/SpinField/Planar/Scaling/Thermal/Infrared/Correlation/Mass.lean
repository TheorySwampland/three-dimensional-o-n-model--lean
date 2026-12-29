module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Separate

/-! The reference density has positive finite mass. Both this
normalization and the resulting variation bound depend only on the
chosen physical test windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation

open Critical Filter MeasureTheory
open Critical.Interaction hiding radius
open QFTInfra.Foundation Collision
open FirstZero.Ball (RealWord Separate integrate)
open scoped Topology ComplexConjugate

variable {P : FieldLaw 2} {H A : Dipole} {K : Kernel 2} {M : MomentFamily 2} {Δ : ℝ}
    {n : ℕ} {l : Fin n → Fin 2} {f : Fin n → RealTest}

open QFTInfra.CFT Stress Stress.Geometry
open FirstZero.Ball (reading)

open Stress.Insertion.Radial (Good)
variable {u v : Plane} {r : ℝ}

theorem Active.integrable (h : Active A) : Integrable (density A) := by
  have h₁ : Integrable ⇑A.1 := A.1.continuous.integrable_of_hasCompactSupport h.admissible.1.1
  have h₂ : Integrable ⇑A.2 := A.2.continuous.integrable_of_hasCompactSupport h.admissible.2.1
  have h₃ := h₁.mul_prod h₂
  exact ((volume_preserving_piFinTwo (fun _ => Point 2)).integrable_comp
    h₃.aestronglyMeasurable).mpr h₃

theorem Active.nonneg (h : Active A) (u : Plane) : 0 ≤ density A u :=
  mul_nonneg (h.admissible.1.2 _) (h.admissible.2.2 _)

theorem Windows.nonneg (h : Windows A H) (w : Layout) : 0 ≤ mass A H w :=
  mul_nonneg (h.outer.nonneg _) (h.inner.nonneg _)

theorem Windows.integrable (h : Windows A H) : Integrable (mass A H) :=
  h.outer.integrable.mul_prod h.inner.integrable

theorem mass_continuous (A H : Dipole) : Continuous (mass A H) := by
  unfold mass density
  fun_prop

theorem Windows.positive (h : Windows A H) : 0 < ∫ w, mass A H w := by
  let : Measure.IsAddHaarMeasure (volume : Measure Plane) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 2 => (volume : Measure (Point 2)))
  let : Measure.IsOpenPosMeasure (volume : Measure Layout) :=
    inferInstanceAs (Measure.IsOpenPosMeasure
      ((volume : Measure Plane).prod (volume : Measure Plane)))
  obtain ⟨u,hu⟩ := h.outer.positive
  obtain ⟨v,hv⟩ := h.inner.positive
  exact integral_pos_of_integrable_nonneg_ne_zero (x := (u,v)) (mass_continuous _ _)
    h.integrable h.nonneg (mul_pos hu hv).ne'

def bound (A H : Dipole) := (∫ w, mass A H w) * 144

theorem Windows.bound_pos (h : Windows A H) : 0 < bound A H :=
  mul_pos h.positive (by norm_num)

variable {S : LatticeFamily} {k : ℕ} {h : Dose.Leg.Geometry K Δ} {e a : ℝ}

def value (h : Dose.Leg.Geometry K Δ) (e : ℝ) (A H : Dipole) (w : Layout) :=
  mass A H w * coefficient h e w.1 w.2

theorem Windows.value_nonneg (hw : Windows A H) (hl : Level h e a) (w : Layout) :
    0 ≤ value h e A H w := by
  rw [value]
  rcases (hw.nonneg w).eq_or_lt with he | he
  · rw [← he,zero_mul]
  exact (mul_pos he (coefficient_pos hl (hw.shell w he.ne'))).le

theorem Windows.value_support (hw : Windows A H) (hl : Level h e a) :
    Function.support (value h e A H) = Function.support (mass A H) := by
  ext w
  simp only [Function.mem_support,value]
  exact ⟨fun hn => (mul_ne_zero_iff.mp hn).1,
    fun hn => mul_ne_zero hn (coefficient_pos hl (hw.shell w hn)).ne'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation
end
