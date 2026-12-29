module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Diamond
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Height
public import UniqueCFT.Geometry.Wedge.Translation
import UniqueCFT.Conformal.Modular.Covariance

/-! Physical translation identifies the real graph of a diamond with that of its vertical cone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open MeasureTheory Set
open UniqueCFT.Modular (localSpace_covariant)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Translation ofSpaceTime shifted conjugate mem_conjugate)
open UniqueCFT.Geometry.Cone (vertical)
open UniqueCFT.Geometry.Sector (cone)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def diamond_translation (T : Translation E) (a : ℝ) : E ≃ₗᵢ[ℂ] E where
  toLinearEquiv := {
    (T.op (ofSpaceTime a 0 0)).toLinearMap with
    invFun := T.op (-(ofSpaceTime a 0 0))
    left_inv := fun x => by
      change (T.op (-(ofSpaceTime a 0 0)) * T.op (ofSpaceTime a 0 0)) x = x
      rw [T.neg_mul]
      rfl
    right_inv := fun x => by
      change (T.op (ofSpaceTime a 0 0) * T.op (-(ofSpaceTime a 0 0))) x = x
      rw [T.mul_neg]
      rfl }
  norm_map' := (T.iso _).norm_map_of_map_zero (map_zero _)

@[simp] theorem diamond_translation_apply (T : Translation E) (a : ℝ) (x : E) :
    diamond_translation T a x = T.op (ofSpaceTime a 0 0) x := rfl

@[simp] theorem diamond_translation_symm_apply (T : Translation E) (a : ℝ) (x : E) :
    (diamond_translation T a).symm x = T.op (-(ofSpaceTime a 0 0)) x := rfl

variable [CompleteSpace E]

def physicalDiamond (G : Ground E) (a b : ℝ) : ClosedSubmodule ℝ E :=
  Vacuum.network G (Margin.wedgeCoordinates '' diamond a b)

variable {G : Ground E} {T : Translation E} {a b : ℝ}
    (ht : T.Covariant G.net.alg) (hΩ : ∀ s : ℝ, T.op (ofSpaceTime s 0 0) G.vacuum = G.vacuum)

include ht hΩ

theorem physicalDiamond_mem (h : 0 < a+b) (x : E) :
    x ∈ physicalDiamond G a b ↔
      T.op (ofSpaceTime a 0 0) x ∈ Vacuum.network G (cone (vertical (a+b))) := by
  let p := ofSpaceTime a 0 0
  let U := diamond_translation T a
  let S := cone (vertical (a+b))
  have hact (A : E →L[ℂ] E) : U.conjStarAlgEquiv A = T.act p A := by
    ext y
    rfl
  have hnet : conjugate U (G.net.alg (shifted p S)) = G.net.alg S := by
    apply VonNeumannAlgebra.ext
    intro A
    rw [mem_conjugate, ht p S (U.conjStarAlgEquiv.symm A), ← hact, StarAlgEquiv.apply_symm_apply]
  have he := localSpace_covariant U (G.net.alg (shifted p S)) G.vacuum x
  have hfix : U G.vacuum = G.vacuum := hΩ a
  rw [hnet, hfix] at he
  simpa only [physicalDiamond, Vacuum.network, diamond_image h, p, S, U,
    diamond_translation_apply] using he

theorem physicalDiamond_resolvent (h : 0 < a+b) (x : E) {t : ℝ} (hr : 0 < t) :
    resolvent (physicalDiamond G a b) x t =
      resolvent (Vacuum.network G (cone (vertical (a+b)))) (T.op (ofSpaceTime a 0 0) x) t := by
  let U := diamond_translation T a
  let K := physicalDiamond G a b
  let L := Vacuum.network G (cone (vertical (a+b)))
  have he (y : E) : y ∈ K ↔ U y ∈ L := physicalDiamond_mem ht hΩ h y
  have hf : ∀ y ∈ K, U y ∈ L := fun y hy => (he y).mp hy
  have hb : ∀ y ∈ L, U.symm y ∈ K := fun y hy =>
    (he (U.symm y)).mpr (by rwa [U.apply_symm_apply])
  change resolvent K x t = resolvent L (U x) t
  refine le_antisymm (resolvent_mono (V := U.toLinearIsometry) hf x hr) ?_
  have hi := resolvent_mono (V := U.symm.toLinearIsometry) hb (U x) hr
  change resolvent L (U x) t ≤ resolvent K (U.symm (U x)) t at hi
  rwa [U.symm_apply_apply] at hi

theorem physicalDiamond_form (h : 0 < a+b) (x : E) :
    form (physicalDiamond G a b) x =
      verticalForm (Vacuum.network G) (T.op (ofSpaceTime a 0 0) x) (a+b) := by
  unfold verticalForm height form
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun _ hr => physicalDiamond_resolvent ht hΩ h x hr

theorem physicalDiamond_finiteForm (h : 0 < a+b) (x : E) :
    FiniteForm (physicalDiamond G a b) x ↔
      FiniteForm (Vacuum.network G (cone (vertical (a+b)))) (T.op (ofSpaceTime a 0 0) x) :=
  integrableOn_congr_fun (fun _ hr => physicalDiamond_resolvent ht hΩ h x hr) measurableSet_Ioi

theorem physicalDiamond_standard (h : 0 < a+b)
    (hs : Standard (Vacuum.network G (cone (vertical (a+b))))) : Standard (physicalDiamond G a b) := by
  let U := diamond_translation T a
  apply hs.transport (U := U.symm)
  intro y
  have he : U.symm y ∈ physicalDiamond G a b ↔
      U (U.symm y) ∈ Vacuum.network G (cone (vertical (a+b))) := physicalDiamond_mem ht hΩ h _
  rw [U.apply_symm_apply] at he
  exact he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
