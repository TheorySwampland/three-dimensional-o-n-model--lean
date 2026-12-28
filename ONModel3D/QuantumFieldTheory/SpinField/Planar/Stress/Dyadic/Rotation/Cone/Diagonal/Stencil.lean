module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Cut

/-! # Splitting the transverse fourth difference between the two vectors -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal

open MeasureTheory Filter
open scoped Topology ComplexConjugate

open NonGaussian
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 IsReflectionPositiveState)
open Spectrum (HalfWord along)

variable {ν : Grid.Law} {N : Normal} {F G : Observable} {w : Site}


variable {D E : Observable}

theorem row_integrable (hν : IsFreeBoundaryState betaChi ν)
    (hF : Side ν N F) (hG : Side ν N G) (n : ℕ) :
    Integrable (fun σ => F σ * G (σ ∘ N.mirror (-(n:ℤ)))) ν.toMeasure :=
  hF.toLocal.mem.integrable_mul
    (hG.toLocal.mem.comp_measurePreserving (N.mirror_preserving (Threshold.reflected hν).1 _))

theorem row_left (hν : IsFreeBoundaryState betaChi ν) (hF : Side ν N F)
    (hG : Side ν N G) (hD : Side ν N D) (hE : Side ν N E) (n : ℕ) :
    row ν N ((2:ℝ) • F - G - D) E n =
      2 * row ν N F E n - row ν N G E n - row ν N D E n := by
  have h₁ := (row_integrable hν hF hE n).const_mul 2
  have h₂ := row_integrable hν hG hE n
  have h₃ := row_integrable hν hD hE n
  simp only [row, Transfer.reflect, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc]
  refine (integral_sub (h₁.sub h₂) h₃).trans ?_
  simp only [Pi.sub_apply]
  rw [integral_sub h₁ h₂, integral_const_mul]

theorem row_right (hν : IsFreeBoundaryState betaChi ν) (hE : Side ν N E)
    (hF : Side ν N F) (hG : Side ν N G) (hD : Side ν N D) (n : ℕ) :
    row ν N E ((2:ℝ) • F - G - D) n =
      2 * row ν N E F n - row ν N E G n - row ν N E D n := by
  have h₁ := (row_integrable hν hE hF n).const_mul 2
  have h₂ := row_integrable hν hE hG n
  have h₃ := row_integrable hν hE hD n
  simp only [row, Transfer.reflect, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
    mul_left_comm (E _) 2]
  refine (integral_sub (h₁.sub h₂) h₃).trans ?_
  simp only [Pi.sub_apply]
  rw [integral_sub h₁ h₂, integral_const_mul]

def stencil (w : Site) (F : Observable) (j : ℤ) : Observable :=
  (2:ℝ) • move (j • w) F - move ((j+1) • w) F - move ((j-1) • w) F

theorem Side.motion (hF : Side ν N F) (hν : IsFreeBoundaryState betaChi ν)
    (hw : N.ht w = 0) (j : ℤ) : Side ν N (Diagonal.move (j • w) F) :=
  hF.move hν (by rw [map_zsmul, hw, smul_zero])

theorem Side.stencil (hF : Side ν N F) (hν : IsFreeBoundaryState betaChi ν)
    (hw : N.ht w = 0) (j : ℤ) : Side ν N (stencil w F j) :=
  (((hF.motion hν hw j).smul 2).sub (hF.motion hν hw _)).sub (hF.motion hν hw _)

theorem row_stencil (hν : IsFreeBoundaryState betaChi ν)
    (hF : Side ν N F) (hG : Side ν N G) (hw : N.ht w = 0) (n : ℕ) (a b : ℤ) :
    row ν N (stencil w F b) (stencil w G a) n =
      difference (trace ν N.v w (flip N G) F n) (b-a) := by
  have hs := row_left hν (hF.motion hν hw b) (hF.motion hν hw (b+1))
    (hF.motion hν hw (b-1)) (hG.stencil hν hw a) n
  refine hs.trans ?_
  have h (j : ℤ) := row_right hν (hF.motion hν hw j) (hG.motion hν hw a)
    (hG.motion hν hw (a+1)) (hG.motion hν hw (a-1)) n
  simp only [stencil,h,row_translate hν hw,difference]
  rw [show b - (a+1) = b-a-1 by omega, show b - (a-1) = b-a+1 by omega,
    show b+1-a = b-a+1 by omega, show b+1-(a+1) = b-a by omega,
    show b+1-(a-1) = b-a+2 by omega, show b-1-a = b-a-1 by omega,
    show b-1-(a+1) = b-a-2 by omega, show b-1-(a-1) = b-a by omega]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal
end
