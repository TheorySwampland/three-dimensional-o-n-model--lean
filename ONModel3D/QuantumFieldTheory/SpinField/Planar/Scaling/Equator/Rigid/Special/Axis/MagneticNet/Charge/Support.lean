module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge.Fourier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge.Overlap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Invariant
public import UniqueCFT.Conformal.Modular.Inclusion.Canonical
import UniqueCFT.Analysis.Modular.Exchange

/-! A separated cyclic window detects the support of any charge
occurring in the Hilbert space. For two overlapping regions this fills
all charges from the invariant part of the second region. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge

open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Modular (Cyclic eq_of_vacuum)
open UniqueCFT.Modular.Inclusion (StandardAt)
open Equator.Loop.Time.Light.Symmetry (dense_eig)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Subgroup (Motion H)} {M R N L : VonNeumannAlgebra H} {Ω : H}
    (hd : ∀ u v : D, Commute u.val v.val)
    (hcompact : ∀ x : H, IsCompact (closure (Set.range fun u : D => u.val x)))
    (hΩ : ∀ u : D, u.val Ω = Ω)
    (hM : StandardAt M Ω) (hR : StandardAt R Ω)
    (hm : ∀ u : D, conjugate u.val M ≤ M)
    (hr : ∀ u : D, conjugate u.val R ≤ R)
    (hsep : ∀ X ∈ M, ∀ Y ∈ R, X (Y Ω) = 0 → X = 0 ∨ Y = 0)

theorem Acts.vacuum {χ : Character D} {Y : H →L[ℂ] H} (hy : Acts χ Y)
    (hΩ : ∀ u : D, u.val Ω = Ω) : Has χ (Y Ω) := by
  intro u
  have he := DFunLike.congr_fun (hy u) (u.val Ω)
  rwa [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,u.val.symm_apply_apply,hΩ,smul_apply] at he

include hd hcompact hΩ hM hR hm hr hsep

theorem support {χ : Character D} {v : H} (hv : Has χ v) (hne : v ≠ 0) :
    ∀ x : H, (∀ X ∈ M, Acts χ X → star X x = 0) → x = 0 := by
  refine joint_kernel_of_annihilator (D := D) (χ := χ.val) (M := M) ?_
  intro Q hQ hq
  obtain ⟨Y,hY,hy,hy₀⟩ := sector_nonzero hd hcompact hΩ hR.2 hr hR.1 hv hne
  have hz : Q (Y Ω) = 0 :=
    sector_annihilate hd hcompact hΩ hM.2 hm hM.1 Q hq _ (hy.vacuum hΩ)
  exact (hsep Q hQ Y hY hz).resolve_right hy₀

theorem fill (hN : Cyclic N.commutant Ω) (hn : ∀ u : D, conjugate u.val N ≤ N)
    (hMN : M ≤ N) (hML : M ≤ L)
    (hfixed : ∀ X ∈ N, (∀ u : D, u.val.conjStarAlgEquiv X = X) → X ∈ L) :
    N ≤ L := by
  refine generated hd hcompact (dense_eig D hd hcompact) hΩ hN hn ?_
  intro χ Y hY hy
  by_cases hv : Y Ω = 0
  · have he : Y = 0 := eq_of_vacuum hN hY (zero_mem _) hv
    rw [he]
    exact zero_mem _
  have hs := support hd hcompact hΩ hM hR hm hr hsep (hy.vacuum hΩ) hv
  exact overlap_mem hMN hML hfixed χ.property.1 hs hY hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge
