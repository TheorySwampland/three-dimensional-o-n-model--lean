module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Truncation.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Tangent.Both

/-! A vacuum preserving change of disk keeps the polynomial coefficient and the preparation rate unchanged. -/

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

theorem prepares (h : U Ω = Ω) (hm : conjugate U M = N) (hx : Prepares M Ω x A) :
    Prepares N Ω (U x) A :=
  Prepares.transport U⁻¹ (fixed h) (inverse hm) (U.symm_apply_apply _) hx

theorem rate (h : U Ω = Ω) (hm : conjugate U M = N)
    (hx : Corner.Approx.Rate M x Ω) : Corner.Approx.Rate N (U x) Ω := by
  obtain ⟨C,hC,hx⟩ := hx
  refine ⟨C,hC,fun k hk => ?_⟩
  obtain ⟨Y,hY,hn,he⟩ := hx k hk
  refine ⟨_,remote hm hY,Relocate.bounded U Y (Real.exp_pos _).le hn,?_⟩
  rwa [vector h,← map_sub,U.norm_map]

theorem test (h : U Ω = Ω) (hm : conjugate U M = N) (hf : Fast.Test N Ω F P m) :
    Fast.Test M Ω (fun x => F (U x)) P m := by
  refine ⟨affine h hm hf.affine,?_,?_⟩
  · intro r hr Y hy hn hx
    have ht : ‖U.conjStarAlgEquiv Y Ω‖ = 1 := by rw [vector h,U.norm_map,hx]
    have h₁ := hf.bound r hr _ (remote hm hy) (Relocate.bounded U Y (Real.exp_pos _).le hn) ht
    rwa [vector h] at h₁
  intro x hx v b hv hp ht
  exact hf.stable (U x) ((U.norm_map x).trans hx) (v := fun j => U (v j))
    (fun j => (U.norm_map _).trans (hv j)) (fun j => prepares h hm (hp j))
    ((U.continuous.tendsto _).comp ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Truncation
end
