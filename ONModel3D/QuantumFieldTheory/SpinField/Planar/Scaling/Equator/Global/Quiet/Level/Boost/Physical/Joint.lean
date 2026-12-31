module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Step.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Turn.Frame

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Weyl.Action

/-! Joint implementation on the physical and magnetic sectors. Equality on magnetic words suffices for comparing the bounded perturbations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Physical


open Critical Critical.Interaction QFTInfra.WightmanAxiom
open Projection.Entire (System)
open Projection.Gevrey (windows)
open Rigid.Special.Axis
open Rigid.Special.Axis.MagneticNet (ground LocalEmbedding wedge_identity kinematics)
open Rigid.Special.Axis.MagneticNet.Shear (Implements)
open Rigid.Special.Axis.Transfer (ImplementsWords)
open UniqueCFT.Cap (rotate)
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open Fold (Joint Moves Separates)

variable {E : Type*} {H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)} {P : FieldLaw 2} {M : MomentFamily 2}
    {G : Ground H} {J : E →ₗᵢ[ℂ] H}

def Coherent (G : Ground H) (A : JointField 2 E (Fin 2)) (J : E →ₗᵢ[ℂ] H)
    (f : Point → Point) (V : Motion H) : Prop :=
  Moves G V f ∧ ∃ U : Motion E, ImplementsWords A U f ∧ ∀ e, J (U e) = V (J e)

def joint (hr : A.IsRegular) (J : E →ₗᵢ[ℂ] H) {Y : ℕ → H}
    (hy : ∀ n, Y n ∈ Set.range J) (hs : ∀ n, Separates G (Y n)) : Joint G Y where
  accepts := Coherent G A J
  one := by
    refine ⟨⟨continuous_id,(fun R h => by rwa [Set.image_id]),fun R _ => ?_⟩,1,
      ⟨id,fun w => by simp [Transfer.mapTests],fun _ _ => rfl,Function.surjective_id⟩,fun _ => rfl⟩
    rw [conjugate_one,Set.image_id]
  mul := by
    rintro f g V W ⟨hv,U,hu,he⟩ ⟨hw,R,hr,he'⟩
    exact ⟨hv.mul hw,U*R,hu.mul hr,fun e => (he (R e)).trans (congrArg V (he' e))⟩
  moves := fun p => p.1
  agree := by
    rintro f V W ⟨-,U,hu,he⟩ ⟨-,R,hR,he'⟩ n
    obtain ⟨x,hx⟩ := hy n
    rw [← hx,← he,← he',hu.eq hR hr (fun _ => rfl)]
  sep := hs

theorem axis (D : System A (windows (5/4))) (hA : A.IsLocal) (hw : A.Represents W)
    (hM : Reconstructs P M W)
    (h : LocalEmbedding (ground D hA hw hM.2.2.2.1) G J)
    (K : Kinematics G) (s : ℝ) :
    Coherent G A J (boost (Real.exp s)) (Stride.axis G s) := by
  let hW := hM.2.2.2.1
  obtain ⟨L⟩ := kinematics D hA hw hM
  obtain ⟨C,hC⟩ := Margin.Wedge.conjugation hM D.regular D.adjoint hw
  have hB := (wedge_identity D hA hw hW C hC).1
  have h₁ : ImplementsWords A
      (boostAt A.vacuum.val ((MagneticNet.net D).cut 0) (Real.exp s)) (boost (Real.exp s)) :=
    (hB _).symm ▸ Transfer.lorentzBoost_implements D.regular D.adjoint hw hW (Real.exp_pos s)
  rw [Stride.axis_eq]
  exact ⟨⟨continuous_boost _,fun _ => Turn.isOpen_boost_image (Real.exp_pos s),
      K.boost_image _ (Real.exp_pos s)⟩,_,h₁,(h.boost_mirror L).1 _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Physical
end
