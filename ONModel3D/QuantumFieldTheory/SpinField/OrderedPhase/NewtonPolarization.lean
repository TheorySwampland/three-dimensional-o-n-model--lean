module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonPointPair
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Direction
import Mathlib.MeasureTheory.Integral.Prod

/-! Real polarization of the Newton covariance. The kernel is symmetric
on all Schwartz windows, and the field pairing uses integrability of
the mixed moments of degree two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open MeasureTheory QFTInfra.Foundation
open Critical (RealTest)

def newtonPair (f g : RealTest) : ℝ :=
  ∫ p : Point 2 × Point 2, f p.1 * g p.2 / (4 * Real.pi * Real.sqrt
    (∑ i, (p.1 i - p.2 i) ^ 2))

theorem newtonPair_symm (f g : RealTest) : newtonPair f g = newtonPair g f := by
  unfold newtonPair
  rw [Measure.volume_eq_prod,← integral_prod_swap]
  apply integral_congr_ae
  filter_upwards with p
  have he (i) : (p.2 i - p.1 i) ^ 2 = (p.1 i - p.2 i) ^ 2 := sub_sq_comm _ _
  simp only [Prod.fst_swap,Prod.snd_swap,he,mul_comm (f p.2)]

theorem newtonPair_add_left (f g u : RealTest) :
    newtonPair (f + g) u = newtonPair f u + newtonPair g u := by
  simp only [newtonPair,add_apply,add_mul,add_div]
  exact integral_add (integrable_newton_pair f u) (integrable_newton_pair g u)

theorem newtonPair_add_right (f g u : RealTest) :
    newtonPair f (g + u) = newtonPair f g + newtonPair f u := by
  rw [newtonPair_symm,newtonPair_add_left,newtonPair_symm g,newtonPair_symm u]

theorem newtonPair_smul_left (t : ℝ) (f g : RealTest) :
    newtonPair (t • f) g = t * newtonPair f g := by
  simp only [newtonPair,smul_apply,smul_eq_mul,mul_assoc,mul_div_assoc,integral_const_mul]

theorem newtonPair_smul_right (t : ℝ) (f g : RealTest) :
    newtonPair f (t • g) = t * newtonPair f g := by
  rw [newtonPair_symm,newtonPair_smul_left,newtonPair_symm g]

theorem newtonPair_polarization (f g : RealTest) :
    newtonPair (f + g) (f + g) = newtonPair f f + 2 * newtonPair f g + newtonPair g g := by
  rw [newtonPair_add_left,newtonPair_add_right,newtonPair_add_right,newtonPair_symm g f]
  ring

variable {N : ℕ+} {μ : FieldLaw N}
  (hi : ∀ (n : ℕ) (g : Fin n → SpinTest N),
    Integrable (fun ω : Field N => ∏ j, ω (g j)) μ.toMeasure)

include hi

theorem integrable_field_pair (u v : SpinTest N) :
    Integrable (fun ω : Field N => ω u * ω v) μ.toMeasure := by
  simpa only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using hi 2 ![u,v]

theorem integral_field_add_sq (u v : SpinTest N) :
    (∫ ω, (ω (u + v)) ^ 2 ∂μ.toMeasure) =
      (∫ ω, (ω u) ^ 2 ∂μ.toMeasure) + 2 * (∫ ω, ω u * ω v ∂μ.toMeasure) +
        ∫ ω, (ω v) ^ 2 ∂μ.toMeasure := by
  have h (ω : Field N) : (ω (u + v)) ^ 2 =
      ω u * ω u + 2 * (ω u * ω v) + ω v * ω v := by rw [map_add]; ring
  have hu := integrable_field_pair hi u u
  have hv := integrable_field_pair hi v v
  have huv := (integrable_field_pair hi u v).const_mul 2
  simp only [h]
  rw [integral_add (by exact hu.add huv) hv,integral_add hu huv,integral_const_mul]
  simp only [sq]

/-- Recover the two spatial slots of the covariance in a fixed spin direction. -/
theorem newton_pair_of_square (b : SpinSpace N) (A : ℝ)
    (hA : ∀ f : RealTest, HasCompactSupport (⇑f) →
      (∫ ω, (ω (directionTest b f)) ^ 2 ∂μ.toMeasure) =
        A * ∫ p : Point 2 × Point 2, f p.1 * f p.2 /
          (4 * Real.pi * Real.sqrt (∑ i, (p.1 i - p.2 i) ^ 2))) :
    ∀ f g : RealTest, HasCompactSupport (⇑f) → HasCompactSupport (⇑g) →
      (∫ ω, ω (directionTest b f) * ω (directionTest b g) ∂μ.toMeasure) =
        A * ∫ p : Point 2 × Point 2, f p.1 * g p.2 /
          (4 * Real.pi * Real.sqrt (∑ i, (p.1 i - p.2 i) ^ 2)) := by
  intro f g hf hg
  change ∀ u : RealTest, HasCompactSupport (⇑u) →
    (∫ ω, (ω (directionTest b u)) ^ 2 ∂μ.toMeasure) = A * newtonPair u u at hA
  have h := hA (f + g) (hf.add hg)
  rw [map_add,integral_field_add_sq hi,hA f hf,hA g hg,newtonPair_polarization] at h
  change _ = A * newtonPair f g
  linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
