module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Identify
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Algebra.Wedge.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Wedge.Total

/-! Bisognano–Wichmann for the two-component magnetic field.
The wedge subspace and the operators on both strip boundaries
are built on the joint vacuum of this reconstruction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical Critical.Interaction QFTInfra.WightmanAxiom
open Projection.Entire (System)
open Projection.Gevrey (windows)
open Transfer (lorentzBoost wedgeVector)
open UniqueCFT.GNS (WedgeWord)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    (S : System A (windows (5/4))) (hl : A.IsLocal)
    (hw : A.Represents W) (hW : IsWightmanMultiplet W)

local notation "G" => ground S hl hw hW
local notation "B" => lorentzBoost S.regular S.adjoint hw hW

theorem wedge_identity (C : Conjugation E)
    (hword : ∀ w, C.act (A.vector w) = A.vector (Transfer.mapTests Margin.Wedge.test w)) :
    (∀ r : ℝ, boostAt (G).vacuum ((net S).cut 0) r = B (Real.log r)) ∧
      ∀ x : E, (mirror (G).base).act x = C.act x := by
  let L := standard (G).base.1 (G).base.2
  have hpair {n : ℕ} (l : Fin n → Fin 2) (u : WedgeWord n) :
      (∀ t, unitary L t (wedgeVector A l u) = B t (wedgeVector A l u)) ∧
        conjugation L (wedgeVector A l u) = C.act (wedgeVector A l u) := by
    obtain ⟨F,hd,hc,hlow,hu⟩ := Margin.Wedge.edges hw hW S C hword l u
    have he := Margin.Wedge.boundary S hl hw hW C hword l u
    exact identify L C (Margin.Wedge.lorentzBoost_zero S.regular S.adjoint hw hW)
      (Margin.Wedge.lorentzBoost_add S.regular S.adjoint hw hW) hd hc hlow hu
      (fun t => (he t).1) (fun t => (he t).2)
  have hd := Transfer.wedge_total S.regular S.adjoint hw hW
  constructor
  · intro r
    change boostAt (G).vacuum ((G).net.cut 0) r = _
    rw [boostAt_eq (G).base]
    apply LinearIsometryEquiv.ext
    refine hd.induction (P := fun v => unitary L (Real.log r) v = B (Real.log r) v)
      (isClosed_eq (unitary _ _).continuous (B _).continuous)
      (fun u => (hpair u.2.1 u.2.2).1 _) (by rw [map_zero,map_zero]) ?_ ?_
    · intro x y hx hy
      rw [map_add,map_add,hx,hy]
    · intro a x hx
      rw [map_smul,map_smul,hx]
  · change ∀ x, conjugation L x = C.act x
    refine hd.induction (P := fun v => conjugation L v = C.act v)
      (isClosed_eq (conjugation _).continuous C.act.continuous)
      (fun u => (hpair u.2.1 u.2.2).2) (by rw [map_zero,map_zero]) ?_ ?_
    · intro x y hx hy
      rw [map_add,map_add,hx,hy]
    · intro a x hx
      rw [map_smulₛₗ,map_smulₛₗ,hx]

theorem kinematics {Q : FieldLaw 2} {M : MomentFamily 2}
    (hM : Reconstructs Q M W) :
    Nonempty (Kinematics (ground S hl hw hM.2.2.2.1)) := by
  let h := hM.2.2.2.1
  obtain ⟨C,hC⟩ := Margin.Wedge.conjugation hM S.regular S.adjoint hw
  obtain ⟨hb,hm⟩ := wedge_identity S hl hw h C hC
  refine ⟨Transfer.kinematics S hw h hl (fun r _ => hb r) ?_⟩
  exact Margin.mirror_image S (mirror (ground S hl hw h).base)
    Margin.Wedge.frame Margin.Wedge.test Margin.Wedge.test_apply
    (fun w => (hm _).trans (hC w)) Margin.Wedge.frame_apply

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
