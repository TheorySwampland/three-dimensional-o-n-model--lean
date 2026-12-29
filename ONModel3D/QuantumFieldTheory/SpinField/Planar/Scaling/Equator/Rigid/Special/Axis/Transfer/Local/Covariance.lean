module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Covariance.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
public import UniqueCFT.Conformal.Modular.Table.Translation

/-! Translation covariance of the actual magnetic net, proved on its
entire pulse generators. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open QFTInfra.WightmanAxiom
open Margin (wedgeCoordinates)
open Projection.Entire (Letter System coeff iterate letter vector word)
open Projection.Gevrey (windows)
open UniqueCFT.Geometry

private theorem shiftEntireWord {q : ℝ} (a : Wedge.Point) (u : List (Letter (windows q))) :
    mapTests (shiftTest a) (word u) = word (u.map (shiftLetter a)) := by
  simp only [mapTests, word, List.map_map]
  congr 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    (hr : A.IsRegular) (had : ∀ i, A.adjoint i = i) (hw : A.Represents W)
    (hW : IsWightmanMultiplet W)

private theorem translation_entire {q : ℝ} (a : Wedge.Point) (u : List (Letter (windows q))) :
    (translation hr had hw hW).op a (vector A u) = vector A (u.map (shiftLetter a)) := by
  change (translation hr had hw hW).op a (A.vector (word u)) = A.vector (word (u.map (shiftLetter a)))
  rw [translation_word, shiftEntireWord]

theorem translation_pulse {q : ℝ} (S : System A (windows q)) (a : Wedge.Point)
    (p : Letter (windows q)) (t : ℝ) :
    (translation hr had hw hW).act a (S.pulse p t) = S.pulse (shiftLetter a p) t := by
  let T := translation hr had hw hW
  have he : T.op a * S.pulse p t = S.pulse (shiftLetter a p) t * T.op a := by
    apply ContinuousLinearMap.ext_on S.total
    rintro _ ⟨u, rfl⟩
    change T.op a (S.pulse p t (vector A u)) =
      S.pulse (shiftLetter a p) t (T.op a (vector A u))
    rw [translation_entire hr had hw hW a u]
    have hiterate (n : ℕ) :
        T.op a (iterate A p u n) =
          iterate A (shiftLetter a p) (u.map (shiftLetter a)) n := by
      simp only [T, iterate, translation_entire, List.map_append, List.map_replicate]
    refine ((S.pulse_sum p u t).mapL (T.op a)).unique ?_
    refine (S.pulse_sum (shiftLetter a p) (u.map (shiftLetter a)) t).congr_fun fun n => ?_
    rw [map_smul, hiterate]
  change (T.op a * S.pulse p t) * T.op (-a) = _
  rw [he, mul_assoc, T.mul_neg, mul_one]

theorem translation_covariant (S : System A (windows (5/4))) :
    (translation hr had hw hW).Covariant (MagneticNet.net S).alg := by
  let T := translation hr had hw hW
  let N := (MagneticNet.net S).alg
  have hmem (a : Wedge.Point) (M : VonNeumannAlgebra E) (B : E →L[ℂ] E) :
      B ∈ Wedge.conjugate (UniqueCFT.Modular.Table.translation T (-a)) M ↔ T.act a B ∈ M := by
    rw [Wedge.mem_conjugate]
    change T.op (-(-a)) * B * T.op (-a) ∈ M ↔ _
    rw [neg_neg]
    rfl
  have forward (a : Wedge.Point) (O : Set Wedge.Point) (B : E →L[ℂ] E)
      (hB : B ∈ N (Wedge.shifted a O)) : T.act a B ∈ N O := by
    have hle : S.algebra (wedgeCoordinates ⁻¹' Wedge.shifted a O) ≤
        Wedge.conjugate (UniqueCFT.Modular.Table.translation T (-a)) (N O) := by
      apply (MagneticNet.algebra_le S).mpr
      intro p hp t
      apply (hmem a (N O) (S.pulse p t)).mpr
      have he : T.act a (S.pulse p t) = S.pulse (shiftLetter a p) t :=
        translation_pulse hr had hw hW S a p t
      rw [he]
      change S.pulse (shiftLetter a p) t ∈ S.algebra (wedgeCoordinates ⁻¹' O)
      exact S.pulse_mem (D := wedgeCoordinates ⁻¹' O) (p := shiftLetter a p) (shiftRealTest_inside a hp) t
    exact (hmem a (N O) B).mp (hle hB)
  change T.Covariant N
  intro a O B
  refine ⟨forward a O B, fun h => ?_⟩
  have hs : Wedge.shifted (-a) (Wedge.shifted a O) = O := by
    ext x
    change x + -a + a ∈ O ↔ x ∈ O
    rw [add_assoc, neg_add_cancel, add_zero]
  have hm : T.act a B ∈ N (Wedge.shifted (-a) (Wedge.shifted a O)) := by rwa [hs]
  simpa only [T.act_inv] using forward (-a) (Wedge.shifted a O) (T.act a B) hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
