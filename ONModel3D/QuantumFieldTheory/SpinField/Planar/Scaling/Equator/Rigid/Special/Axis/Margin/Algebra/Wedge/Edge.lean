module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Continuation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Algebra.Wedge.Conjugation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Lorentz.Geometry
public import UniqueCFT.Conformal.Diamond.BoostGroup

/-! The two edges of the magnetic wedge continuation are the actual boost and its reflected vector. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Wedge

open Critical (RealTest)
open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open Equator.Projection.Entire (System)
open Equator.Projection.Gevrey (windows)
open Transfer (lorentzBoost lorentz lorentzTest lorentz_word mapTests wedgeVector)
open UniqueCFT.Diamond (boostMatrix boostMatrix_add boostMatrix_proper boostTest boostTest_adjoint)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.GNS (WedgeWord)
open UniqueCFT.GNS.Spectrum (reflectionTest reflectionTest_apply)
open UniqueCFT.Modular
open scoped ComplexConjugate Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    (hr : A.IsRegular) (had : ∀ i, A.adjoint i = i) (hw : A.Represents W)
    (hW : IsWightmanMultiplet W)

theorem lorentzBoost_add (s t : ℝ) :
    lorentzBoost hr had hw hW (s+t) = lorentzBoost hr had hw hW s * lorentzBoost hr had hw hW t := by
  let U (L : {L : Matrix (Fin 3) (Fin 3) ℝ // IsProperOrthochronous L}) :=
    lorentz hr had hw hW L.val L.property
  have hmat : (⟨boostMatrix 0 (s+t),boostMatrix_proper 0 (s+t)⟩ :
      {L : Matrix (Fin 3) (Fin 3) ℝ // IsProperOrthochronous L}) =
      ⟨boostMatrix 0 s * boostMatrix 0 t,
        Transfer.proper_mul (boostMatrix_proper 0 s) (boostMatrix_proper 0 t)⟩ :=
    Subtype.ext (boostMatrix_add 0 s t)
  exact (congrArg U hmat).trans
    (Transfer.lorentz_mul hr had hw hW (boostMatrix_proper 0 s) (boostMatrix_proper 0 t))

theorem lorentzBoost_zero : lorentzBoost hr had hw hW 0 = 1 := by
  have he := lorentzBoost_add hr had hw hW 0 0
  rw [add_zero] at he
  exact (mul_right_cancel ((one_mul _).trans he)).symm

private theorem mapTests_ofFn {n : ℕ} (l : Fin n → Fin 2) (f : Fin n → SchwartzMap (Point 2) ℂ)
    (R : SchwartzMap (Point 2) ℂ → SchwartzMap (Point 2) ℂ) :
    mapTests R (List.ofFn fun i => (l i,f i)) = List.ofFn (fun i => (l i,R (f i))) := by
  rw [mapTests,List.map_ofFn]
  rfl

private theorem boost_complexify (t : ℝ) (f : RealTest) :
    lorentzTest (boostMatrix 0 t) (boostMatrix_proper 0 t) (JointField.complexify f) =
      JointField.complexify (boostTest 0 t f) := by
  apply SchwartzMap.ext
  intro x
  simp only [Transfer.lorentzTest_apply,JointField.complexify,SchwartzMap.postcompCLM_apply,
    boostTest_adjoint]

private theorem mirror_complexify (f : RealTest) :
    test (JointField.complexify f) = JointField.complexify (reflectionTest f) := by
  apply SchwartzMap.ext
  intro x
  simp only [test_apply,frame_apply,JointField.complexify,SchwartzMap.postcompCLM_apply,
    Complex.ofRealCLM_apply,Complex.conj_ofReal,reflectionTest_apply,
    UniqueCFT.GNS.Spectrum.reflection]

theorem boost_word {n : ℕ} (l : Fin n → Fin 2) (f : Fin n → RealTest) (t : ℝ) :
    lorentzBoost hr had hw hW t (A.wordVector l (fun i => JointField.complexify (f i))) =
      A.wordVector l (fun i => JointField.complexify (boostTest 0 t (f i))) := by
  unfold JointField.wordVector lorentzBoost
  rw [lorentz_word,mapTests_ofFn]
  simp only [boost_complexify]

omit [CompleteSpace E] in
theorem mirror_word (C : Conjugation E)
    (hword : ∀ w, C.act (A.vector w) = A.vector (mapTests test w))
    {n : ℕ} (l : Fin n → Fin 2) (f : Fin n → RealTest) :
    C.act (A.wordVector l (fun i => JointField.complexify (f i))) =
      A.wordVector l (fun i => JointField.complexify (reflectionTest (f i))) := by
  unfold JointField.wordVector
  rw [hword,mapTests_ofFn]
  simp only [mirror_complexify]

theorem edges (S : System A (windows (5/4))) (C : Conjugation E)
    (hword : ∀ w, C.act (A.vector w) = A.vector (mapTests test w))
    {n : ℕ} (l : Fin n → Fin 2) (u : WedgeWord n) :
    ∃ F : ℂ → E, DifferentiableOn ℂ F Borchers.interior ∧ ContinuousOn F Borchers.strip ∧
      (∀ t : ℝ, F t = lorentzBoost S.regular S.adjoint hw hW t (wedgeVector A l u)) ∧
      ∀ t : ℝ, F (t + π * Complex.I) =
        C.act (lorentzBoost S.regular S.adjoint hw hW t (wedgeVector A l u)) := by
  obtain ⟨F,hd,hc,hl,hu⟩ := MagneticNet.continue_word S.regular S.adjoint hw hW l u
  refine ⟨F,hd,hc,?_,?_⟩
  · intro t
    rw [wedgeVector,boost_word]
    exact hl t
  · intro t
    rw [wedgeVector,boost_word,mirror_word C hword]
    exact hu t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Wedge
end
