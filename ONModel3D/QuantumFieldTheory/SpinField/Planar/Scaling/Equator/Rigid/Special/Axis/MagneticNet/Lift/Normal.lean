module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Kinematics
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Boost.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Translate
import Mathlib.Tactic.Ring

/-! One nonzero boost and the time direction span the normal
two-plane. No separate covariance of the zero-time magnetic law
under the spatial lattice displacements is required. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical Critical.Interaction QFTInfra.WightmanAxiom
open Projection.Gevrey (windows)
open UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Wedge

variable {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {A : JointField 2 E (Fin 2)}
    (S : Projection.Entire.System A (windows (5/4))) (hl : A.IsLocal) (hw : A.Represents W)
    (hM : Reconstructs Q M W)


theorem boost_translation {r : ℝ} (hr : 0 < r) (p : Point) (x : E) :
    boostAt (ground S hl hw hM.2.2.2.1).vacuum ((ground S hl hw hM.2.2.2.1).net.cut 0) r ((Transfer.translation S.regular S.adjoint hw hM.2.2.2.1).op p x) =
      (Transfer.translation S.regular S.adjoint hw hM.2.2.2.1).op (boost r p) (boostAt (ground S hl hw hM.2.2.2.1).vacuum ((ground S hl hw hM.2.2.2.1).net.cut 0) r x) := by
  obtain ⟨C,hC⟩ := Margin.Wedge.conjugation hM S.regular S.adjoint hw
  have hb := (wedge_identity S hl hw hM.2.2.2.1 C hC).1 r
  have he := Transfer.lorentzBoost_implements S.regular S.adjoint hw hM.2.2.2.1 hr
  have ht := Transfer.translation_implements S.regular S.adjoint hw hM.2.2.2.1
  have hu := (he.mul (ht p)).eq ((ht (boost r p)).mul he) S.regular (by
    intro a
    simp [boost,add_div,mul_add])
  change boostAt (ground S hl hw hM.2.2.2.1).vacuum ((net S).cut 0) r ((Transfer.translation S.regular S.adjoint hw hM.2.2.2.1).op p x) =
    (Transfer.translation S.regular S.adjoint hw hM.2.2.2.1).op (boost r p) (boostAt (ground S hl hw hM.2.2.2.1).vacuum ((net S).cut 0) r x)
  rw [hb]
  exact DFunLike.congr_fun hu x

theorem normal_translation {G : Ground H} {J : E →ₗᵢ[ℂ] H} {T : Translation H}
    (h : LocalEmbedding (ground S hl hw hM.2.2.2.1) G J)
    (hT : T.Covariant G.net.alg) (hv : ∀ p, T.op p G.vacuum = G.vacuum)
    (hs : Null.Spectrum T)
    (ht : ∀ t x, J ((Transfer.translation S.regular S.adjoint hw hM.2.2.2.1).op (ofSpaceTime t 0 0) x) = T.op (ofSpaceTime t 0 0) (J x))
    (s : ℝ) (x : E) :
    J ((Transfer.translation S.regular S.adjoint hw hM.2.2.2.1).op (s,0,s) x) = T.op (s,0,s) (J x) := by
  obtain ⟨K⟩ := kinematics S hl hw hM
  have ha (t : ℝ) (y : E) :
      J ((Transfer.translation S.regular S.adjoint hw hM.2.2.2.1).op (boost 2 (ofSpaceTime t 0 0)) y) =
        T.op (boost 2 (ofSpaceTime t 0 0)) (J y) := by
    obtain ⟨z,rfl⟩ := (boostAt (ground S hl hw hM.2.2.2.1).vacuum ((ground S hl hw hM.2.2.2.1).net.cut 0) 2).surjective y
    rw [← boost_translation S hl hw hM (r := 2) (by norm_num),
      (h.boost_mirror K).1,ht,(Null.translate hT hv hs).1 2 (by norm_num),
      (h.boost_mirror K).1]
  have hp : (s,0,s) = ofSpaceTime (-5*s/3) 0 0 + boost 2 (ofSpaceTime (4*s/3) 0 0) := by
    ext <;> simp [ofSpaceTime,boost] <;> ring
  rw [hp,(Transfer.translation S.regular S.adjoint hw hM.2.2.2.1).add,T.add,mul_apply_eq_comp,mul_apply_eq_comp,ht,ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
