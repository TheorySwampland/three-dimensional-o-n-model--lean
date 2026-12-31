module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Insert.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Balance.Regular
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Balance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Scalar

/-! The cocycle changes the modular action by conjugation on the
algebra. Use the relative modular motion on the off-diagonal slot,
then normalize the vector without changing its real subspace. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Insert

open Complex Perturb UniqueCFT.Modular
open MirrorCap.Balance (scaled_cyclic scaled_space)
open NormedSpace (normalize norm_normalize)
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type} {M : VonNeumannAlgebra H} {Ω : H} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {A W : ℂ → H →L[ℂ] H} {V : ι → ℂ → H →L[ℂ] H} {i : ι}
    (T : Twist h h' (fun z => -V i z) A W)

include T

theorem conjugate (t : ℝ) {X : H →L[ℂ] H} (hX : X ∈ M) :
    (unitary (standard T.regular.first T.regular.first') t).conjStarAlgEquiv X =
      A t * (unitary (standard h h') t).conjStarAlgEquiv X * W t := by
  let S := Relative.slot H
  refine ContinuousLinearMap.ext fun z => ?_
  let x := S.part T.regular 0 1 (-t) z
  have hs : S.part T.regular 0 1 t x = z := S.part_neg T.regular 0 1 t z
  have hy := DFunLike.congr_fun (S.flow_row T.regular t hX)
    (S.flow T.regular t (S.put 0 1 x))
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply,
    S.left_put,ite_eq_left rfl,S.flow_put,S.flow_put,S.left_put,ite_eq_left rfl,hs] at hy
  have hu := congrArg (ContinuousLinearMap.adjoint (S.put 0 1)) hy
  rw [S.take_put,S.take_put,ite_eq_left ⟨rfl,rfl⟩,ite_eq_left ⟨rfl,rfl⟩,T.flow_first] at hu
  rw [← hu,← hs,T.flow_first,mul_apply_eq_comp,← mul_apply_eq_comp (W _) (A _),T.left,
    one_apply_eq_self,mul_apply_eq_comp]
  change _ = A t ((unitary (standard h h') t).conjStarAlgEquiv X (unitary (standard h h') t x))
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply]
  rfl

theorem turned (hV : ∀ j, Orbit h h' (V j)) (j : ι) :
    Orbit T.regular.first T.regular.first' (turn V A W j) where
  entire := (T.entire.mul (hV j).entire).mul T.back_entire
  mem z := mul_mem (mul_mem (T.mem _) ((hV j).mem _)) (T.back_mem _)
  move t z := by
    rw [conjugate T t (X := turn V A W j z) (mul_mem (mul_mem (T.mem _) ((hV j).mem _)) (T.back_mem _))]
    simp only [turn,T.shift,T.back_shift,(hV j).move,map_mul,mul_assoc]

theorem shifted (hV : ∀ j, Orbit h h' (V j)) (hΩ : ‖Ω‖ = 1) :
    let η := normalize (A (Real.pi * I) Ω)
    ∃ (g : Cyclic M η) (g' : Cyclic M.commutant η), ∀ j, Orbit g g' (turn V A W j) := by
  intro η
  have ha := inv_ne_zero (norm_ne_zero_iff.mpr (T.vector_ne_zero hΩ (Real.pi * I)))
  have g : Cyclic M η := scaled_cyclic T.regular.first ha
  have g' : Cyclic M.commutant η := scaled_cyclic T.regular.first' ha
  have he : standard g g' = standard T.regular.first T.regular.first' :=
    StandardSubspace.ext (scaled_space M _ ha)
  refine ⟨g,g',fun j => ⟨(turned T hV j).entire,(turned T hV j).mem,fun t z => ?_⟩⟩
  rw [he,(turned T hV j).move]

theorem pairing {c : ι → ℝ} (hV : ∀ j, Orbit h h' (V j)) (hb : ∀ j, ‖V j 0‖ ≤ c j)
    (hΩ : ‖Ω‖ = 1) {a : ℝ} {j : ι} {l : List (ℝ × ι)} (hl : Ordered ((a,j)::l)) (v : H) :
    let y := A (Real.pi * I) Ω
    ‖⟪v, ‖y‖⁻¹ • path V Ω i A W ((a,j)::l) Real.pi []⟫_ℂ‖ ≤
      Level.cost c ((a,j)::l) * (‖v‖ ^ (1-a/Real.pi) *
        sight M.commutant (normalize y) v ^ (a/Real.pi)) := by
  intro y
  obtain ⟨g,g',hg⟩ := shifted T hV hΩ
  have hc (k : ι) : ‖turn V A W k 0‖ ≤ c k := by
    rw [turn,T.zero,T.back_zero,one_mul,mul_one]
    exact hb k
  have h₁ : ‖normalize y‖ ≤ 1 := (norm_normalize (T.vector_ne_zero hΩ _)).le
  have he := (orbitWords hg hc).inner_le h₁ _ _ _ _ rfl hl v
  rw [finish _ _ _ _ _ hl]
  simpa only [orbitWord,NormedSpace.normalize,ContinuousLinearMap.map_smul_of_tower] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Insert
end
