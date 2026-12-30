module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Disk.Arc
public import UniqueCFT.Conformal.Domain.Smooth
public import UniqueCFT.Entropy.WordConjugation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Antiunitary
import Mathlib.Tactic.Ring

/-! Differentiation of the symmetric product of two time translations
and a reflected time translation at a vector fixed by the reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Arc

open UniqueCFT.Geometry.Wedge
open Thermal.Dose.Transport.Physical (Triangle)
open Filter
open scoped Topology InnerProductSpace Real
open UniqueCFT.Diamond.Domain
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : OneParameterUnitaryGroup H} {x D : H}

theorem moving {a : ℝ → ℝ} {d : ℝ} (ha : HasDerivAt a d 0) (hz : a 0 = 0)
    (hx : x ∈ U.generatorDomain) {F : ℝ → H} (hf : HasDerivAt F D 0) (h₀ : F 0 = x) :
    HasDerivAt (fun s => U.U (a s) (F s)) (D + d • velocity U x) 0 := by
  have hd := (hasDerivAt_energy U hx).scomp_of_eq 0 ha hz.symm
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf hd ⊢
  let V := fun s : ℝ => s⁻¹ • (F (0+s) - F 0)
  have ht : Tendsto V (𝓝[≠] 0) (𝓝 D) := hf
  have h₁ : Tendsto (fun s => U.U (a s) (V s-D)) (𝓝[≠] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_orbit]
    exact tendsto_iff_norm_sub_tendsto_zero.mp ht
  have h₂ := ((U.continuous D).continuousAt.comp ha.continuousAt).tendsto
    |>.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  have hv : Tendsto (fun s => U.U (a s) (V s)) (𝓝[≠] 0) (𝓝 D) := by
    simpa only [Function.comp_def,map_sub,sub_add_cancel,hz,U.zero,one_apply_eq_self,zero_add]
      using h₁.add h₂
  refine (hv.add hd).congr fun s => ?_
  simp only [Function.comp_apply,V,ContinuousLinearMap.map_smul_of_tower,map_sub,zero_add,h₀,
    ← smul_add,sub_add_sub_cancel]

omit [CompleteSpace H] in
theorem reflect (J : Conjugation H) {F : ℝ → H} (hf : HasDerivAt F D 0) :
    HasDerivAt (fun s => J.act (F s)) (J.act D) 0 :=
  (Thermal.Dose.Transport.Physical.real J).hasFDerivAt.comp_hasDerivAt 0 hf

def speed (b : ℝ) (J : Conjugation H) (v : H) :=
  (b * (1/4:ℝ)) • v + J.act ((4*((1/2:ℝ)/b)) • v) + (b * (1/4:ℝ)) • v

theorem product (J : Conjugation H) (hx : x ∈ U.generatorDomain) (hj : J.act x = x) (b : ℝ) :
    HasDerivAt (fun s => U.U (b*step s)
      (J.act (U.U (4*(bend s/b)) (J.act (U.U (b*step s) x)))))
      (speed b J (velocity U x)) 0 := by
  have ha := step_deriv.const_mul b
  have hb := (turn_deriv.div_const b).const_mul 4
  have h₁ : HasDerivAt (fun s => U.U (b*step s) x) ((b*(1/4:ℝ)) • velocity U x) 0 :=
    (hasDerivAt_energy U hx).scomp_of_eq 0 ha (by rw [step_zero,mul_zero])
  have h₂ := moving hb (by simp [turn_zero]) hx (reflect J h₁)
    (by simp only [step_zero,mul_zero,U.zero,one_apply_eq_self,hj])
  have h₃ := moving ha (by simp [step_zero]) hx (reflect J h₂)
    (by simp only [step_zero,turn_zero,mul_zero,zero_div,U.zero,one_apply_eq_self,hj])
  simpa only [speed,map_add,J.twice] using h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Arc
