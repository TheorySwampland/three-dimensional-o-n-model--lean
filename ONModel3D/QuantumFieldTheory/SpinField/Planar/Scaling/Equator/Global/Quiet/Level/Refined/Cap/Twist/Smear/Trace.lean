module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Strip
import Mathlib.Tactic.Linarith

/-! A vector in the standard real subspace gives a scalar trace at
height π/2 against every test vector. The strip identity then holds
for the entire vector average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear

open Filter MeasureTheory Set
open Complex (I)
open Real (exp)
open scoped Topology Real ComplexConjugate

variable {n : ℕ} {z w : ℂ} {s t L : ℝ}
open UniqueCFT.Modular
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : StandardSubspace H} {x y v : H}

open Refined.Quarter (along along_reach along_zero)

theorem trace (hx : x ∈ S.toClosedSubmodule) (v : H) :
    ∃ F, Trace F (π/2) (fun t => ⟪v,unitary S t x⟫_ℂ)
      (fun t => ⟪v,unitary S t (along S x (π/2))⟫_ℂ) := by
  have hg := UniqueCFT.Modular.Graph.fixed hx
  have h := along_reach hg (a := 0) le_rfl (half_pos Real.pi_pos)
    (by linarith only [Real.pi_pos])
  rw [along_zero hg,zero_add] at h
  obtain ⟨F,hd,hc,⟨C,hC⟩,hf,hg⟩ := h
  let L := innerSL ℂ v
  refine ⟨L ∘ F,half_pos Real.pi_pos,L.continuous.comp_continuousOn hc,
    L.differentiable.comp_differentiableOn hd,⟨‖L‖*C,fun w hw => ?_⟩,fun t => ?_,fun t => ?_⟩
  · exact (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hC w hw.1 hw.2) (norm_nonneg L))
  · rw [Function.comp_apply,hf]
    rfl
  rw [Function.comp_apply,hg]
  rfl

theorem orbit_shift (hx : x ∈ S.toClosedSubmodule) (hn : 0 < n) (z : ℂ) :
    orbit S n z (along S x (π/2)) = orbit S n (z+height) x := by
  refine ext_inner_left ℂ fun v => ?_
  obtain ⟨_,hf⟩ := trace hx v
  rw [pairing S hn,pairing S hn]
  exact hf.shift hn z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear
end
