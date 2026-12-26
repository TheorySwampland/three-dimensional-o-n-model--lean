module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Shell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Distance

/-! The exterior pairs are separated from the mediator shells. The
two middle scales may coincide, so this geometry also covers the
diagonal estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered

open QFTInfra.Foundation Estimate
open Quad (d d_symm)

variable {H p s t q : ℝ} {P T U Q : Pair}

theorem zone (hP : Shell H p P) (hT : Shell H s T) (hU : Shell H t U) (hQ : Shell H q Q)
    (hps : Gap H p s) (hst : s ≤ t) (htq : Gap H t q) :
    Zone (spread H) (cut H s) (cut H t) (cut H q) P Q T U := by
  have hpt : Gap H p t := le_trans hps hst
  have hsq := htq.left hP.base hT.pos hst
  have hpq := htq.left hP.base hP.pos (hpt.le hP.base hP.pos)
  have hden := mul_nonneg zero_le_two (zero_le_one.trans hP.base)
  refine ⟨spread_one hP.base,cut_pos hP.base hT.pos,div_le_div_of_nonneg_right hst hden,
    div_le_div_of_nonneg_right (htq.le hP.base hU.pos) hden,hP.sep,hQ.sep,hP.inner hps,
    Ordered.clear hP hQ hpq,?_,?_,?_,?_⟩
  · exact (between hP hQ hpq (x := P.1) (y := Q.1) (by simp [ends]) (by simp [ends])).2
  · exact fun _ hu => between hP hT hps (by simp [ends]) hu
  · exact fun _ hi => between hP hU hpt (by simp [ends]) hi
  · intro w hw
    have far (y : Point 2) (hy : y ∈ ends Q) : cut H q ≤ d y w := by
      rw [d_symm]
      rcases List.mem_append.mp hw with h | h
      · exact (between hT hQ hsq h hy).1
      · exact (between hU hQ htq h hy).1
    exact ⟨far _ (by simp [ends]),far _ (by simp [ends])⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered
