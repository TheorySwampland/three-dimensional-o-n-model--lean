module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Turn.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Turn.Second
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Lift.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Kinematics
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Weyl.Action

/-! Every rotation of the physical net can be implemented so that it acts on
an embedded magnetic sector as the rotation of all smeared fields. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.WightmanAxiom Matrix
open QFTInfra.Foundation.Minkowski
open Projection.Entire (System)
open Projection.Gevrey (windows)
open Rigid.Special.Axis
open Rigid.Special.Axis.Margin (wedgeCoordinates)
open Rigid.Special.Axis.MagneticNet (ground LocalEmbedding wedge_identity kinematics)
open Rigid.Special.Axis.MagneticNet.Shear (Implements Step action word)
open Rigid.Special.Axis.MagneticNet.Swap (exchange exchange_apply exchange_twice)
open Rigid.Special.Axis.Transfer (ImplementsWords lorentz lorentzFrame frame frame_motion)
open UniqueCFT.Cap (rotate)
open UniqueCFT.Diamond (boostMatrix boostMatrix_proper)
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular UniqueCFT.Modular.Inclusion

theorem second_frame (t : ℝ) (x : QFTInfra.Foundation.Point 2) :
    wedgeCoordinates (lorentzFrame (boostMatrix 1 t) (boostMatrix_proper 1 t) x) =
      exchange (boost (Real.exp t) (exchange (wedgeCoordinates x))) := by
  rw [Transfer.lorentzFrame_apply]
  have h0 : (boostMatrix 1 t *ᵥ x) 0 = Real.cosh t * x 0 + Real.sinh t * x 2 := by
    simp [boostMatrix, mulVec, dotProduct, Fin.sum_univ_succ]
  have h1 : (boostMatrix 1 t *ᵥ x) 1 = x 1 := by
    simp [boostMatrix, mulVec, dotProduct, Fin.sum_univ_succ]
  have h2 : (boostMatrix 1 t *ᵥ x) 2 = Real.sinh t * x 0 + Real.cosh t * x 2 := by
    simp [boostMatrix, mulVec, dotProduct, Fin.sum_univ_succ]
  simp only [Margin.wedgeCoordinates_apply, ofSpaceTime, boost, exchange_apply, h0, h1, h2,
    Real.cosh_eq, Real.sinh_eq, div_eq_mul_inv, ← Real.exp_neg]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp <;> ring

/-- A word of boosts is a proper Lorentz transformation. -/
theorem exists_matrix (w : List Step) :
    ∃ (L : Matrix (Fin 3) (Fin 3) ℝ) (hL : IsProperOrthochronous L), ∀ p, frame 0 L hL p = word w p := by
  induction w with
  | nil =>
    refine ⟨1,Transfer.proper_one,fun p => ?_⟩
    rw [Transfer.frame_one]
    exact add_zero p
  | cons s w ih =>
    obtain ⟨L,hL,h⟩ := ih
    obtain ⟨M,hM,hs⟩ : ∃ (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : IsProperOrthochronous M),
        ∀ p, frame 0 M hM p = action s p := by
      obtain ⟨b,r,hr⟩ := s
      cases b
      · refine ⟨_,boostMatrix_proper 0 (Real.log r),fun p => ?_⟩
        rw [Transfer.frame_apply,Transfer.lorentzFrame_boost_log hr,
          ContinuousLinearEquiv.apply_symm_apply,add_zero]
        rfl
      · refine ⟨_,boostMatrix_proper 1 (Real.log r),fun p => ?_⟩
        rw [Transfer.frame_apply,second_frame,Real.exp_log hr,
          ContinuousLinearEquiv.apply_symm_apply,add_zero]
        rfl
    refine ⟨M*L,Transfer.proper_mul hM hL,fun p => ?_⟩
    have ht := congrArg (fun e : UniqueCFT.Geometry.Wedge.Point ≃ₜ UniqueCFT.Geometry.Wedge.Point => e p)
      (Transfer.frame_trans 0 0 hM hL)
    simp only [map_zero,add_zero] at ht
    exact ht.symm.trans ((congrArg (frame 0 M hM) (h p)).trans (hs _))

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)} {P : FieldLaw 2} {M : MomentFamily 2}
    (D : System A (windows (5/4))) (hA : A.IsLocal) (hw : A.Represents W)
    {G : Ground H} {J : E →ₗᵢ[ℂ] H} {T : Translation H} {S : Motion H}

/-- Rotations of the physical net restrict to rotations of the fields. -/
theorem exists_rotation (hM : Reconstructs P M W)
    (h : LocalEmbedding (ground D hA hw hM.2.2.2.1) G J) (hS : Implements G T exchange S)
    (hs : S * S = 1) (hb : ∀ r > 0, Implements G T (boost r) (boostAt G.vacuum (G.net.cut 0) r))
    (θ : ℝ) :
    ∃ (V : Motion H) (U : Motion E), Implements G T (rotate θ) V ∧
      ImplementsWords A U (rotate θ) ∧ ∀ x, J (U x) = V (J x) := by
  let hW := hM.2.2.2.1
  obtain ⟨K⟩ := kinematics D hA hw hM
  obtain ⟨C,hC⟩ := Margin.Wedge.conjugation hM D.regular D.adjoint hw
  have hB := (wedge_identity D hA hw hW C hC).1
  have frames (w : List Step) : ∃ U : Motion E, ImplementsWords A U (word w) ∧
      U A.vacuum.val = A.vacuum.val ∧ ∀ O, IsOpen O →
        conjugate U ((MagneticNet.net D).alg O) = (MagneticNet.net D).alg (word w '' O) := by
    obtain ⟨L,hL,he⟩ := exists_matrix w
    have hf : (frame 0 L hL : _ → _) = word w := funext he
    exact ⟨frame_motion D hw hW 0 L hL,hf ▸ Transfer.frame_motion_implements D hw hW 0 L hL,
      Transfer.frame_motion_vacuum D hw hW 0 L hL,fun O ho => by
        rw [← hf]
        exact Transfer.frame_motion_image D hw hW 0 L hL O ho⟩
  obtain ⟨q,hq⟩ := exists_turn (Real.pi/2)
  obtain ⟨Q,hQ,hQv,hQi⟩ := frames q
  rw [funext hq] at hQ hQi
  have step (s : Step) : ∃ (V : Motion H) (U : Motion E), Implements G T (action s) V ∧
      ImplementsWords A U (action s) ∧ ∀ x, J (U x) = V (J x) := by
    obtain ⟨b,r,hr⟩ := s
    have h₁ : ImplementsWords A (boostAt A.vacuum.val ((MagneticNet.net D).cut 0) r) (boost r) :=
      (hB r).symm ▸ Transfer.lorentzBoost_implements D.regular D.adjoint hw hW hr
    cases b
    · exact ⟨_,_,hb r hr,h₁,(h.boost_mirror K).1 r⟩
    obtain ⟨U,hU,-,-⟩ := frames [(true,⟨r,hr⟩)]
    refine ⟨S * boostAt G.vacuum (G.net.cut 0) r * S,U,(hS.mul (hb r hr)).mul hS,hU,fun x => ?_⟩
    have hc : U * Q = Q * boostAt A.vacuum.val ((MagneticNet.net D).cut 0) r := by
      refine (hU.mul hQ).eq (hQ.mul h₁) D.regular fun p => ?_
      change exchange (boost r (exchange (rotate (Real.pi/2) p))) = rotate (Real.pi/2) (boost r p)
      rw [quarter,quarter,exchange_twice]
      apply congrArg exchange
      simp [boost]
    obtain ⟨y,rfl⟩ := Q.surjective x
    exact (congrArg J (congrArg (fun Z : Motion E => Z y) hc)).trans
      (second h K hS hs hQv hQi r y)
  have words (w : List Step) : ∃ (V : Motion H) (U : Motion E), Implements G T (word w) V ∧
      ImplementsWords A U (word w) ∧ ∀ x, J (U x) = V (J x) := by
    induction w with
    | nil =>
      obtain ⟨U,hU,-,-⟩ := frames []
      refine ⟨1,U,Implements.one G T,hU,fun x => ?_⟩
      have h1 : U = 1 := hU.eq (V := 1) (k := id)
        ⟨id,fun w => by simp [Transfer.mapTests],fun _ _ => rfl,Function.surjective_id⟩ D.regular fun _ => rfl
      rw [h1]
      rfl
    | cons s w ih =>
      obtain ⟨V₁,U₁,ha,hb,hc⟩ := step s
      obtain ⟨V₂,U₂,ha',hb',hc'⟩ := ih
      refine ⟨V₁*V₂,U₁*U₂,ha.mul ha',hb.mul hb',fun x => ?_⟩
      change J (U₁ (U₂ x)) = V₁ (V₂ (J x))
      rw [hc,hc']
  obtain ⟨w,hw'⟩ := exists_turn θ
  obtain ⟨V,U,h₁,h₂,h₃⟩ := words w
  rw [funext hw'] at h₁ h₂
  exact ⟨V,U,h₁,h₂,h₃⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
