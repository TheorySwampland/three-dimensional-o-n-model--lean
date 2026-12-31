module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Blend.State
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The contraction from the common representation controls not
just one vector, but the simultaneous sum of two squared norms
after applying any element of the algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Blend

open ContinuousLinearMap
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply expect_star_mul)
open Read.Align (Close start start_norm contract)
open scoped ComplexOrder InnerProductSpace

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : VonNeumannAlgebra H} {Ω x y : H} {Y W : H →L[ℂ] H} {t ε : ℝ}

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {f : A →ₚ[ℂ] ℂ}
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)}

open UniformSpace (Completion)

private theorem applied (T : f.GNS →L[ℂ] H) (h : T (start f) = Ω)
    (he : ∀ a, π a ∘L T = T ∘L f.gnsStarAlgHom a) (z : f.PreGNS) :
    T z = π (f.ofPreGNS z) Ω := by
  rw [← h,← comp_apply,he,comp_apply]
  have hh : f.gnsStarAlgHom (f.ofPreGNS z) (start f) = (z : f.GNS) := by
    change f.gnsNonUnitalStarAlgHom (f.ofPreGNS z) (f.toPreGNS 1) = _
    rw [f.gnsNonUnitalStarAlgHom_apply_coe]
    change ((f.toPreGNS (f.ofPreGNS z * f.ofPreGNS (f.toPreGNS 1)) : f.PreGNS) : f.GNS) = _
    rw [f.ofPreGNS_toPreGNS,mul_one,f.toPreGNS_ofPreGNS]
  rw [hh]

theorem Majorant.control (h : Majorant π Ω (Y Ω) ε t f)
    {T : f.GNS →L[ℂ] H} (hT : T (start f) = Ω)
    (he : ∀ a, π a ∘L T = T ∘L f.gnsStarAlgHom a)
    (hc : ∀ a, π a * Y = Y * π a) (z : f.GNS) :
    (1-t)*‖T z‖^2 + t*‖Y (T z)‖^2 ≤ ‖z‖^2 := by
  have hu := (T.continuous.norm.pow 2).const_mul (1-t)
  have hv := ((Y.continuous.comp T.continuous).norm.pow 2).const_mul t
  refine Completion.induction_on z (isClosed_le (hu.add hv) (continuous_norm.pow 2)) ?_
  intro v
  have hp := (Complex.nonneg_iff.mp (f.map_nonneg
    (star_mul_self_nonneg (f.ofPreGNS v)))).1
  have hy : Y (π (f.ofPreGNS v) Ω) = π (f.ofPreGNS v) (Y Ω) := by
    exact DFunLike.congr_fun (hc _).symm Ω
  rw [applied T hT he,hy,Completion.norm_coe,f.preGNS_norm_def,Real.sq_sqrt hp]
  exact h.second _

omit [PartialOrder A] [StarOrderedRing A] in
theorem intertwines {ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)} {T : K →L[ℂ] H}
    (h : ∀ a, π a ∘L T = T ∘L ρ a) (a : A) :
    π a * (T ∘L adjoint T) = (T ∘L adjoint T) * π a := by
  have he := congrArg (fun L => adjoint L) (h (star a))
  simp only [map_star,star_eq_adjoint,adjoint_comp,adjoint_adjoint] at he
  change π a ∘L (T ∘L adjoint T) = (T ∘L adjoint T) ∘L π a
  rw [← comp_assoc,h,comp_assoc,← he,comp_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Blend
