module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Weyl.Action
public import UniqueCFT.Geometry.Wedge.Weyl

/-! Exact null-coordinate Weyl relations on the two-component
Wightman Hilbert space, with the physical longitudinal boosts. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open QFTInfra.WightmanAxiom
open UniqueCFT.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    (hr : A.IsRegular) (had : ∀ i, A.adjoint i = i) (hw : A.Represents W)
    (hW : IsWightmanMultiplet W)

local notation "T" => translation hr had hw hW
local notation "move" => UniqueCFT.Modular.Table.translation T

private theorem vertical_action (c : ℝ) :
    ImplementsWords A (move (0,0,c)) (Wedge.nullMove 0 0 c) := by
  have he : Wedge.nullMove 0 0 c = fun p : Wedge.Point => p + (0,0,c) := by
    funext p
    ext <;> simp [Wedge.nullMove]
  rw [he]
  exact translation_implements hr had hw hW _

private def verticalFlow : Wedge.Flow (Wedge.Motion E) where
  atTime c := move (0,0,c)
  add s t :=
    (vertical_action hr had hw hW (s+t)).eq
      ((vertical_action hr had hw hW s).mul (vertical_action hr had hw hW t)) hr fun p => by
        change Wedge.nullMove 0 0 (s+t) p = Wedge.nullMove 0 0 s (Wedge.nullMove 0 0 t p)
        rw [Wedge.nullMove_comp]
        simp

private def weylOperator (a b : ℝ) : Wedge.Motion E :=
  move (0,a,a*b) * lorentzWeyl hr had hw hW b

private theorem weyl_action (a b : ℝ) :
    ImplementsWords A (weylOperator hr had hw hW a b) (Wedge.weylMove a b) := by
  have he : Wedge.weylMove a b =
      (fun p : Wedge.Point => p + (0,a,a*b)) ∘ Wedge.weylMove 0 b := by
    funext p
    ext <;> simp [Wedge.weylMove, Wedge.nullMove]
    ring
  rw [he]
  exact (translation_implements hr had hw hW _).mul (lorentzWeyl_implements hr had hw hW b)

def weyl : Wedge.Weyl (Wedge.Motion E) where
  vertical := verticalFlow hr had hw hW
  op := weylOperator hr had hw hW
  product a b d e :=
    ((weyl_action hr had hw hW a b).mul (weyl_action hr had hw hW d e)).eq
      ((vertical_action hr had hw hW _).mul (weyl_action hr had hw hW _ _)) hr
      (Wedge.weylMove_product a b d e)
  central a b t := by
    apply ((weyl_action hr had hw hW a b).mul (vertical_action hr had hw hW t)).eq
      ((vertical_action hr had hw hW t).mul (weyl_action hr had hw hW a b)) hr
    intro p
    change Wedge.weylMove a b (Wedge.nullMove 0 0 t p) =
      Wedge.nullMove 0 0 t (Wedge.weylMove a b p)
    ext <;> simp [Wedge.weylMove, Wedge.nullMove]
    ring

theorem weyl_op (a b : ℝ) : (weyl hr had hw hW).op a b =
    move (0,a,a*b) * lorentzWeyl hr had hw hW b := by rfl

theorem weyl_vertical (c : ℝ) : (weyl hr had hw hW).vertical c = move (0,0,c) := by rfl

theorem vacuum_weyl (a b : ℝ) :
    (weyl hr had hw hW).op a b A.vacuum.val = A.vacuum.val := by
  exact (weyl_action hr had hw hW a b).vacuum

theorem vacuum_vertical (c : ℝ) :
    (weyl hr had hw hW).vertical c A.vacuum.val = A.vacuum.val := by
  exact (vertical_action hr had hw hW c).vacuum

theorem boost_weyl {r : ℝ} (hr₀ : 0 < r) (a b : ℝ) :
    lorentzBoost hr had hw hW (Real.log r) * (weyl hr had hw hW).op a b =
      (weyl hr had hw hW).op a (r*b) * lorentzBoost hr had hw hW (Real.log r) := by
  exact ((lorentzBoost_implements hr had hw hW hr₀).mul (weyl_action hr had hw hW a b)).eq
    ((weyl_action hr had hw hW a (r*b)).mul (lorentzBoost_implements hr had hw hW hr₀)) hr
    (Wedge.boost_weyl hr₀ a b)

theorem boost_vertical {r : ℝ} (hr₀ : 0 < r) (c : ℝ) :
    lorentzBoost hr had hw hW (Real.log r) * (weyl hr had hw hW).vertical c =
      (weyl hr had hw hW).vertical (r*c) * lorentzBoost hr had hw hW (Real.log r) := by
  apply ((lorentzBoost_implements hr had hw hW hr₀).mul (vertical_action hr had hw hW c)).eq
    ((vertical_action hr had hw hW (r*c)).mul (lorentzBoost_implements hr had hw hW hr₀)) hr
  intro p
  change Wedge.boost r (Wedge.nullMove 0 0 c p) = Wedge.nullMove 0 0 (r*c) (Wedge.boost r p)
  ext <;> simp [Wedge.boost, Wedge.nullMove, mul_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
