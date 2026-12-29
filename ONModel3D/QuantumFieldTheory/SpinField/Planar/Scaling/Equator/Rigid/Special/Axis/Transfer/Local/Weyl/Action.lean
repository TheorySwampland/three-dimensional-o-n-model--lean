module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Lorentz.Geometry
public import UniqueCFT.Conformal.Modular.Table.Translation

/-! A spacetime action is determined on the joint Hilbert space by its
inverse pullback on every word, including both magnetic labels. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical.Vacuum QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open Margin (wedgeCoordinates)
open UniqueCFT.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def ImplementsWords (A : JointField 2 E (Fin 2)) (U : Wedge.Motion E)
    (g : Wedge.Point → Wedge.Point) : Prop :=
  ∃ σ : Window 2 → Window 2,
    (∀ w, U (A.vector w) = A.vector (mapTests σ w)) ∧
    (∀ f p, σ f (wedgeCoordinates.symm (g p)) = f (wedgeCoordinates.symm p)) ∧
    Function.Surjective g

namespace ImplementsWords

variable {A : JointField 2 E (Fin 2)} {U V : Wedge.Motion E}
    {g k : Wedge.Point → Wedge.Point}

theorem mul (hU : ImplementsWords A U g) (hV : ImplementsWords A V k) :
    ImplementsWords A (U*V) (g ∘ k) := by
  obtain ⟨σ, hσ, hg, hsg⟩ := hU
  obtain ⟨τ, hτ, hk, hsk⟩ := hV
  refine ⟨σ ∘ τ, fun w => ?_, fun f p => ?_, hsg.comp hsk⟩
  · change U (V (A.vector w)) = _
    rw [hτ, hσ]
    simp only [mapTests, List.map_map]
    rfl
  · change σ (τ f) (wedgeCoordinates.symm (g (k p))) = f (wedgeCoordinates.symm p)
    rw [hg, hk]

theorem eq (hU : ImplementsWords A U g) (hV : ImplementsWords A V k) (hr : A.IsRegular)
    (h : ∀ p, g p = k p) : U = V := by
  obtain ⟨σ, hσ, hg, hsg⟩ := hU
  obtain ⟨τ, hτ, hk, _⟩ := hV
  have he : σ = τ := by
    funext f
    apply SchwartzMap.ext
    intro x
    obtain ⟨p, hp⟩ := hsg (wedgeCoordinates x)
    have hx : wedgeCoordinates.symm (g p) = x := by
      rw [hp, ContinuousLinearEquiv.symm_apply_apply]
    rw [← hx, hg, h p, hk]
  apply motion_ext_on_words hr
  intro w
  rw [hσ, hτ, he]

theorem vacuum (hU : ImplementsWords A U g) : U A.vacuum.val = A.vacuum.val := by
  obtain ⟨_, hw, _, _⟩ := hU
  exact hw []

end ImplementsWords

variable [CompleteSpace E] {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    (hr : A.IsRegular) (had : ∀ i, A.adjoint i = i) (hw : A.Represents W)
    (hW : IsWightmanMultiplet W)

theorem translation_implements (a : Wedge.Point) :
    ImplementsWords A (UniqueCFT.Modular.Table.translation (translation hr had hw hW) a)
      (fun p => p+a) := by
  refine ⟨shiftTest a, translation_word hr had hw hW a, fun f p => ?_,
    fun q => ⟨q-a, sub_add_cancel q a⟩⟩
  rw [shiftTest_apply, map_add, add_sub_cancel_right]

theorem lorentz_implements (L : Matrix (Fin 3) (Fin 3) ℝ) (hL : IsProperOrthochronous L)
    {g : Wedge.Point → Wedge.Point}
    (hg : ∀ x, wedgeCoordinates (lorentzFrame L hL x) = g (wedgeCoordinates x)) :
    ImplementsWords A (lorentz hr had hw hW L hL) g := by
  refine ⟨lorentzTest L hL, lorentz_word hr had hw hW L hL, fun f p => ?_, fun p => ?_⟩
  · have he : wedgeCoordinates.symm (g p) = lorentzFrame L hL (wedgeCoordinates.symm p) := by
      apply wedgeCoordinates.injective
      rw [ContinuousLinearEquiv.apply_symm_apply, hg, ContinuousLinearEquiv.apply_symm_apply]
    rw [he, lorentzTest_apply, ← lorentzFrame_symm_apply L hL, ContinuousLinearEquiv.symm_apply_apply]
  · refine ⟨wedgeCoordinates ((lorentzFrame L hL).symm (wedgeCoordinates.symm p)), ?_⟩
    rw [← hg, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

theorem lorentzWeyl_implements (b : ℝ) :
    ImplementsWords A (lorentzWeyl hr had hw hW b) (Wedge.weylMove 0 b) :=
  lorentz_implements hr had hw hW _ _ (lorentzFrame_weyl b)

theorem lorentzBoost_implements {r : ℝ} (hr₀ : 0 < r) :
    ImplementsWords A (lorentzBoost hr had hw hW (Real.log r)) (Wedge.boost r) :=
  lorentz_implements hr had hw hW _ _ (lorentzFrame_boost_log hr₀)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
