module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Disk.Expect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Generator.Balance
import UniqueCFT.Conformal.Diamond.ConeEnergy
import Mathlib.Tactic.Ring

/-! At radius two the coefficients of the two translation energies
in the modular generator are exactly one and minus one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Generator

open UniqueCFT.Geometry.Wedge
open scoped Topology InnerProductSpace Real ComplexConjugate
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open Rigid.Special.Axis.Dilation (Space Speed along unit power)
open Thermal.Dose.Transport.Physical (clock disk disk_standard turn)
open Disk (double_standard)
open UniqueCFT.Diamond.Domain
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open MirrorCap.Arc

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {V : ℝ → Motion H} {x : H}

theorem product {U : OneParameterUnitaryGroup H} (J : Conjugation H)
    (hx : x ∈ U.generatorDomain) (hy : J.act x ∈ U.generatorDomain) :
    HasDerivAt (fun s => U.U (2*step s)
      (J.act (U.U (4*(bend s/2)) (J.act (U.U (2*step s) x)))))
      ((2*(1/4:ℝ)) • velocity U x + J.act ((4*((1/2:ℝ)/2)) • velocity U (J.act x)) +
        (2*(1/4:ℝ)) • velocity U x) 0 := by
  have ha := step_deriv.const_mul 2
  have hb := (turn_deriv.div_const 2).const_mul 4
  have h₁ : HasDerivAt (fun s => U.U (2*step s) x) ((2*(1/4:ℝ)) • velocity U x) 0 :=
    (hasDerivAt_energy U hx).scomp_of_eq 0 ha (by rw [step_zero,mul_zero])
  have h₂ := moving hb (by simp [turn_zero]) hy (reflect J h₁)
    (by simp only [step_zero,mul_zero,U.zero,one_apply_eq_self])
  have h₃ := moving ha (by simp [step_zero]) hx (reflect J h₂)
    (by simp only [step_zero,turn_zero,mul_zero,zero_div,U.zero,one_apply_eq_self,J.twice])
  simpa only [map_add,J.twice] using h₃

theorem pair (J : Conjugation H) (hx : x ∈ (along T unit).generatorDomain)
    (hy : J.act x ∈ (along T unit).generatorDomain) :
    let U := along T unit
    ⟪x,(2*(1/4:ℝ)) • velocity U x + J.act ((4*((1/2:ℝ)/2)) • velocity U (J.act x)) +
        (2*(1/4:ℝ)) • velocity U x⟫_ℂ =
      Complex.I * ((power T unit x - power T unit (J.act x) : ℝ) : ℂ) := by
  intro U
  have he (a : ℝ) (y : H) (h : y ∈ U.generatorDomain) :
      ⟪y,a • velocity U y⟫_ℂ = a * (Complex.I * (power T unit y : ℂ)) := by
    have hp : ⟪y,UniqueCFT.Diamond.Domain.energy U y⟫_ℂ = (power T unit y : ℂ) := by
      refine Complex.ext rfl ?_
      rw [Complex.ofReal_im]
      exact energy_real U h
    change ⟪y,(a:ℂ) • (Complex.I • UniqueCFT.Diamond.Domain.energy U y)⟫_ℂ = _
    rw [inner_smul_right,inner_smul_right,hp]
  have hm (y : H) : ⟪x,J.act y⟫_ℂ = conj ⟪J.act x,y⟫_ℂ := by
    rw [inner_conj_symm,← J.inner_eq (J.act x) y,J.twice]
  rw [inner_add_right,inner_add_right,hm,he _ _ hx,he _ _ hy,map_mul,map_mul,Complex.conj_I]
  simp only [Complex.conj_ofReal]
  push_cast
  ring

theorem disk_deriv (S : Space G T V) (h : Speed G T)
    (hx : x ∈ (along T unit).generatorDomain)
    (hy : (mirror (double_standard G two_pos)).act x ∈ (along T unit).generatorDomain) :
    ∃ D, HasDerivAt (fun t => motion (standard (disk_standard h two_pos).1
        (disk_standard h two_pos).2) t x) D 0 ∧
      ⟪x,D⟫_ℂ = Complex.I * ((power T unit x -
        power T unit ((mirror (double_standard G two_pos)).act x) : ℝ) : ℂ) := by
  refine ⟨_,?_,pair _ hx hy⟩
  have he (t : ℝ) : motion (standard (disk_standard h two_pos).1 (disk_standard h two_pos).2) t x =
      (Thermal.Dose.Transport.Physical.clock T (2*step t) * Thermal.Dose.Transport.Physical.turn (mirror (double_standard G two_pos))
        (Thermal.Dose.Transport.Physical.clock T (4*(bend t/2))) * Thermal.Dose.Transport.Physical.clock T (2*step t)) x :=
    DFunLike.congr_fun (factor S h two_pos t) x
  simp_rw [he]
  exact product _ hx hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Generator
