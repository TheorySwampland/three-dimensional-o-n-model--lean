module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Truncation.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Echo.Value

/-! The unitary pullback preserves all four normalized perturbations in the complex vacuum response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Truncation

open Filter
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant conjugate_inv mem_conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (conjugate_mem)
open UniqueCFT.Modular (Cyclic cyclic_conjugate)
open Refined.Blend (Affine)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} {Ω x y z v : H} {F : H → ℝ}
    {U : Motion H} {Y : H →L[ℂ] H} {A P : ℝ} {m : ℕ}

variable {B C : VonNeumannAlgebra H} {J : H → ℝ}

omit [CompleteSpace H] in
theorem response (h : U Ω = Ω) (F : H → ℝ) (x : H) :
    Local.response (fun z => F (U z)) Ω x = Local.response F Ω (U x) := by
  simp only [Local.response,map_add,map_sub,h]

omit [CompleteSpace H] in
theorem value (h : U Ω = Ω) (F : H → ℝ) (x : H) :
    Echo.value (fun z => F (U z)) Ω x = Echo.value F Ω (U x) := by
  have hw : Echo.weight (fun z => F (U z)) = fun z => Echo.weight F (U z) := by
    funext z
    simp only [Echo.weight,Read.Mix.direction,map_smul,U.norm_map]
  rw [Echo.value,Echo.value,hw,response h,response h,map_smul,map_smul]

theorem common (h : U Ω = Ω) (hb : conjugate U M = B) (hc : conjugate U N = C)
    (hg : ∀ z, Tangent.Both B C z Ω → Echo.value F Ω z = Echo.value J Ω z)
    (hx : Tangent.Both M N x Ω) :
    Echo.value (fun z => F (U z)) Ω x = Echo.value (fun z => J (U z)) Ω x := by
  rw [value h,value h]
  exact hg (U x) ⟨rate h hc hx.1,rate h (dual hb) hx.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Truncation
end
