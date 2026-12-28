module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Colour.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Crossing
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! At least half the weight lies on configurations in which neither
colour connects the inner box to the exterior. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Colour

open NonGaussian NonGaussian.Bridge Threshold Classical
open NonGaussian.Bridge.Chain (Z)
open scoped ENNReal

theorem safe_of_twist (ht : Current.BoundedTwist) :
    ∃ L : ℕ, 10 ≤ L ∧ ∀ (i : ℕ) (Λ : Finset Site) (z : Site) (q : ↥Λ → ℝ),
      0 ≤ q → q ≤ 1 →
      let g := freeGraph betaChi_pos.le Λ
      Z g q / 2 ≤ ∑' n, if Safe g (fun x => x.val - z ∈ box (10 * 2^i))
        (fun x => x.val - z ∉ box (L * 2^i)) n then weight g q n else 0 := by
  obtain ⟨L,hL,hh⟩ := Crossing.bound ht
  exact ⟨L,hL,fun i Λ z q hq hq' => safe_bound _ _ _ hq (hh i Λ z q hq hq')⟩

/-- The same aspect ratio works at all scales and all centres, in every
finite volume and for every squared radius profile between zero and one. -/
theorem safe :
    ∃ L : ℕ, 10 ≤ L ∧ ∀ (i : ℕ) (Λ : Finset Site) (z : Site) (q : ↥Λ → ℝ),
      0 ≤ q → q ≤ 1 →
      let g := freeGraph betaChi_pos.le Λ
      Z g q / 2 ≤ ∑' n, if Safe g (fun x => x.val - z ∈ box (10 * 2^i))
        (fun x => x.val - z ∉ box (L * 2^i)) n then weight g q n else 0 :=
  safe_of_twist Current.bounded_twist

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Colour
