module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Algebra.Wedge.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Kinematics
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Wedge.Local
import UniqueCFT.Analysis.Modular.Complement
import UniqueCFT.Conformal.Modular.Covariance

/-! The lower and upper wedge edges belong to the real wedge space and its symplectic complement. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Wedge

open QFTInfra.WightmanAxiom
open Equator.Projection.Entire (System)
open Equator.Projection.Gevrey (windows)
open Transfer (lorentzBoost mapTests wedgeVector)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.GNS (WedgeWord)
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular (localSpace localSpace_covariant localSpace_commutant selfAdjoint_mem)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    (S : System A (windows (5/4))) (hl : A.IsLocal)
    (hw : A.Represents W) (hW : IsWightmanMultiplet W)

local notation "M" => Net.cut (UniqueCFT.Modular.Inclusion.Ground.net (MagneticNet.ground S hl hw hW)) 0
local notation "Ω" => UniqueCFT.Modular.Inclusion.Ground.vacuum (MagneticNet.ground S hl hw hW)
local notation "B" => lorentzBoost S.regular S.adjoint hw hW

theorem boost_mem (t : ℝ) {x : E} (hx : x ∈ localSpace M Ω) :
    B t x ∈ localSpace M Ω := by
  have hM := Transfer.boost_image S hw hW (Real.exp_pos t) (region 0) (isOpen_region 0)
  rw [Real.log_exp,boost_region (Real.exp_pos t),smul_zero] at hM
  have hΩ : B t Ω = Ω := Transfer.lorentz_vacuum S.regular S.adjoint hw hW _ _
  have ht := (localSpace_covariant (B t) M Ω x).mp hx
  change B t x ∈ localSpace
    (conjugate (B t) ((MagneticNet.net S).alg (region 0))) (B t Ω) at ht
  rwa [hM,hΩ] at ht

theorem reflected_mem (C : Conjugation E)
    (hword : ∀ w, C.act (A.vector w) = A.vector (mapTests test w))
    {x : E} (hx : x ∈ localSpace M Ω) :
    C.act x ∈ (localSpace M Ω).symplComp := by
  let G := MagneticNet.ground S hl hw hW
  have hΩ : C.act Ω = Ω := hword []
  have hM : C.image M = G.net.alg (opposite 0) := by
    change C.image ((MagneticNet.net S).alg (region 0)) =
      (MagneticNet.net S).alg (opposite 0)
    rw [mirror_image S C frame test test_apply hword frame_apply _ (isOpen_region 0)]
    simp only [opposite,neg_zero]
  have hle : G.net.alg (opposite 0) ≤ (M).commutant := G.locality.opposite_le 0
  rw [← localSpace_commutant G.base.1]
  refine closure_minimal ?_ ((localSpace (M).commutant Ω).isClosed.preimage C.act.continuous) hx
  rintro _ ⟨D,hD,hself,rfl⟩
  have hd := C.push_mem_image hD
  rw [hM] at hd
  have hs : IsSelfAdjoint (C.push D) := by
    rw [IsSelfAdjoint,← C.push_star,hself.star_eq]
  have he := selfAdjoint_mem (hle hd) hs Ω
  rwa [C.push_apply,hΩ] at he

theorem boundary (C : Conjugation E)
    (hword : ∀ w, C.act (A.vector w) = A.vector (mapTests test w))
    {n : ℕ} (l : Fin n → Fin 2) (u : WedgeWord n) (t : ℝ) :
    B t (wedgeVector A l u) ∈ localSpace M Ω ∧
      C.act (B t (wedgeVector A l u)) ∈ (localSpace M Ω).symplComp := by
  have hx := boost_mem S hl hw hW t (Transfer.wedge_mem S hl hw hW l u)
  exact ⟨hx,reflected_mem S hl hw hW C hword hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Wedge
end
