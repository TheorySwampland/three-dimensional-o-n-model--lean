module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset.Limit.Ring

/-! On a thermal split root, the weighted reset replaces one reading by its joint forecast. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset

open Critical Filter MeasureTheory
open Equator.Loop.Time.Light
open Collar (predicted)

variable (β : ℕ → Length.Band) (V : Ultrafilter Index) (a : ℕ → Spacing) (X Z Y : Set ℂ)

/-- The controlled reset with a clip on each side. -/
def weighted (hz : Disjoint X Z) : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer :=
  Law.op V (clip β a X Z Y) (clip_bound β a X Z Y) * Ultra.operator V (reset β a X Z hz) *
    Law.op V (clip β a X Z Y) (clip_bound β a X Z Y)

variable {V a X Z Y}

theorem shrink_outside (hz : Disjoint X Z) (hd : Disjoint X Y) (hZY : Disjoint Z Y) :
    Law.Outside V a Y (shrink β a X Z Y) := by
  rw [shrink_balance β a hz Y]
  exact balance_outside β V a hd subset_rfl fun y hy h =>
    h.elim (fun h => Set.disjoint_left.mp hd h hy) fun h => Set.disjoint_left.mp hZY h hy

theorem weighted_root (hz : Disjoint X Z) (hd : Disjoint X Y) (hZY : Disjoint Z Y)
    (f g : Law.FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1) (hg : ∀ p w, |g p w| ≤ 1)
    (hof : Law.Outside V a Y f) (hog : Law.Outside V a X g) :
    weighted β V a X Z Y hz (Law.op V f hf (Law.op V g hg (Ultra.vector V (Law.root β a X Y hd)))) =
      Law.op V (shrink β a X Z Y) (shrink_bound β a X Z Y) (Law.op V g hg
        (Law.op V (predicted β a (X ∪ Y) fun p w => shrink β a X Z Y p w * f p w)
          (predicted_bound β _ (Law.product_bound _ _ (shrink_bound β a X Z Y) hf))
          (Ultra.vector V (Law.root β a X Y hd)))) := by
  simp only [weighted, Law.op, mul_apply_eq_comp, Ultra.operator_vector]
  apply Ultra.vector_eq
  filter_upwards [hof, hog, shrink_outside β (V := V) (a := a) hz hd hZY] with p h₁ h₂ h₃
  refine PiLp.ext fun w => ?_
  have hw := row_weighted β a X Z Y hd hz p f g h₂ w
  have hav := average_predicted β a X Y hd (fun p w => shrink β a X Z Y p w * f p w) p
    (fun x y h => by rw [h₃ x y h, h₁ x y h]) w
  refine hw.trans ?_
  change (Law.row (shrink β a X Z Y) p (Law.row g p (Law.row (average β a X Y _) p
    ((Law.root β a X Y hd).val p)))) w = (Law.row (shrink β a X Z Y) p (Law.row g p
      (Law.row (predicted β a (X ∪ Y) _) p ((Law.root β a X Y hd).val p)))) w
  rw [Law.row_apply, Law.row_apply, Law.row_apply, Law.row_apply, Law.row_apply, Law.row_apply,
    Law.root_apply]
  refine congrArg (fun s : ℂ => (shrink β a X Z Y p w : ℂ) * ((g p w : ℂ) * s)) ?_
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hav]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset
end
