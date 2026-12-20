module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.RotorMoment

/-! Identify the entries of the marked Hessian with the four diagonal
spin products and two copies of the planar cross entry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

open Matrix MeasureTheory
open scoped ComplexConjugate

def readingMatrix (u v : Rotor) : Matrix (Fin 4) (Fin 4) ℝ :=
  pairMatrix (bitZero u * bitZero v) (bitZero u * bitOne v)
    (bitOne u * bitZero v) (bitOne u * bitOne v) (crossEntry u v)

theorem crossEntry_eq (u v : Rotor) :
    (complexSpin u / 2 * (conj (complexSpin v) / 2)).re = crossEntry u v := by
  rw [div_mul_div_comm,show (2:ℂ) * 2 = ((4:ℝ) : ℂ) by norm_num,Complex.div_ofReal_re,
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  simp [crossEntry,planeX,planeY]

theorem crossEntry_eq' (u v : Rotor) :
    (conj (complexSpin u) / 2 * (complexSpin v / 2)).re = crossEntry u v := by
  rw [mul_comm,crossEntry_eq]
  unfold crossEntry
  ring

theorem openReading_real (r t : Fin 4) (u v : Rotor) :
    (openReading r t u v).re = readingMatrix u v r t := by
  fin_cases r <;> fin_cases t <;>
    norm_num [openReading,readingMatrix,pairMatrix,bitZero,bitOne,crossEntry_eq,crossEntry_eq',
      -Complex.mul_re] <;> simp

namespace EasyPlane

variable {V E : Type} [Fintype V] [Fintype E] (G : EasyPlane V E) (w : V → Profile)

theorem openMatrix_raw (i j : V) (r t : Fin 4) :
    openMatrix i j w (fun ω => (G.weight ω : ℂ)) r t =
      G.raw w (fun ω => readingMatrix (ω i) (ω j) r t) := by
  have hi : Integrable (fun ω => openReading r t (ω i) (ω j) * (G.weight ω : ℂ))
      (productLaw w) := ((continuous_openReading r t i j).mul
        (Complex.continuous_ofReal.comp G.continuous_weight)).integrable_of_hasCompactSupport
          (.of_compactSpace _)
  simp only [openMatrix,Matrix.of_apply,real_integral_eq hi,Complex.mul_re,
    openReading_real,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,raw]

theorem openMatrix_eq (i j : V) :
    openMatrix i j w (fun ω => (G.weight ω : ℂ)) =
      pairMatrix
        (G.raw w (fun ω => bitZero (ω i) * bitZero (ω j)))
        (G.raw w (fun ω => bitZero (ω i) * bitOne (ω j)))
        (G.raw w (fun ω => bitOne (ω i) * bitZero (ω j)))
        (G.raw w (fun ω => bitOne (ω i) * bitOne (ω j)))
        (G.raw w (fun ω => planeX (ω i) * planeX (ω j)) / 2) := by
  rw [← raw_cross]
  ext r t
  rw [openMatrix_raw]
  fin_cases r <;> fin_cases t <;> first | rfl | exact (G.raw_const w 0).trans (zero_mul _)

end EasyPlane

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
