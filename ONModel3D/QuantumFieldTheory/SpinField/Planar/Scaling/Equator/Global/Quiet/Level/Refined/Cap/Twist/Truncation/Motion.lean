module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Relocate.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Fast.Criterion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Inversion.Conjugate
public import UniqueCFT.Conformal.Modular.Limit.Base

/-! Unitary transport of prepared vectors and affine identities along the two disk algebras. -/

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

theorem dual (h : conjugate U M = N) : conjugate U M.commutant = N.commutant := by
  rw [← conjugate_commutant,h]

theorem inverse (h : conjugate U M = N) : conjugate U⁻¹ N = M := by
  rw [← h,conjugate_inv]

omit [CompleteSpace H] in
theorem fixed (h : U Ω = Ω) : U⁻¹ Ω = Ω :=
  U.symm_apply_eq.mpr h.symm

theorem cyclic (h : U Ω = Ω) (hm : conjugate U M = N)
    (hc : Cyclic N Ω) : Cyclic M Ω := cyclic_conjugate hc (fixed h) (inverse hm)

theorem remote (hm : conjugate U M = N) (hY : Y ∈ M.commutant) :
    U.conjStarAlgEquiv Y ∈ N.commutant := by
  rw [← dual hm]
  exact conjugate_mem U hY

theorem vector (h : U Ω = Ω) (Y : H →L[ℂ] H) : U.conjStarAlgEquiv Y Ω = U (Y Ω) := by
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,U.symm_apply_eq.mpr h.symm]

theorem prepared (h : U Ω = Ω) (hm : conjugate U M = N)
    (hx : Blend.Prepared M Ω x) : Blend.Prepared N Ω (U x) := by
  obtain ⟨Y,hY,rfl⟩ := hx
  exact ⟨_,remote hm hY,(vector h Y).symm⟩

theorem together (hm : conjugate U M = N) (hx : Corner.Mix.Together M x y z v) :
    Corner.Mix.Together N (U x) (U y) (U z) (U v) := by
  subst N
  intro a ha
  have he := hx _ (mem_conjugate.mp ha)
  rw [Relocate.push U _ x,Relocate.push U _ y,Relocate.push U _ z,Relocate.push U _ v,
    U.conjStarAlgEquiv.apply_symm_apply] at he
  exact he

theorem affine (h : U Ω = Ω) (hm : conjugate U M = N) (hf : Affine N Ω F) :
    Affine M Ω (fun x => F (U x)) := by
  constructor
  · intro x hx a ha
    rw [map_smul,hf.scale (prepared h hm hx) a ha]
  intro x y z v hx hy hz hv ht
  exact hf.pair (prepared h hm hx) (prepared h hm hy) (prepared h hm hz) (prepared h hm hv)
    (together hm ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Truncation
end
