module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Telescope
import Mathlib.Tactic.Abel

/-! Split each change into two genuine projectors. The inward
and outward patterns use the appropriate chart on their own sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Speed.Depth.Radial.Magnetic.Word
variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
  (b : Book κ) (L : Space J →ₗ[J] J) (D : Module.End J (κ → J))
  (B : Spacing) (q : Sphere)

variable (z w : Atlas.Space)

def strips (L : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    (f g : κ → Space J) (x : Space J) :=
  ∑ i, (∑ j, Book.entry D i j * L (g j * x)) • f i

theorem erase_eq (x : Space J) :
    b.erase L D q x = x - strips L D (b.front J q) (b.rear J q) x := rfl

def induced : Space J →ₗ[J] J :=
  L.comp (lift J z w).toLinearMap

def cut (z w : Atlas.Space) (x : Space J) (i : ℕ) :=
  let u := b.packet (induced L z w) D B q x i
  let s := Book.sphere B (move z w q) i
  let r := Book.sphere B q i
  strips (induced L z w) D (b.front J s) (lift J w z ∘ b.rear J s) u -
    strips (induced L z w) D (lift J z w ∘ b.front J r) (b.rear J r) u

theorem cut_eq (x : Space J) (i : ℕ)
    (h : ∀ k, let r := b.rear J (Book.sphere B (move z w q) i) k
      lift J z w (lift J w z r) = r) :
    changeAt b L D B q z w (induced L z w) x i = cut b L D B q z w x i := by
  let y := b.packet (induced L z w) D B q x i
  let r := Book.sphere B q i
  let s := Book.sphere B (move z w q) i
  change lift J z w (b.erase (induced L z w) D r y) - b.erase L D s (lift J z w y) = _
  rw [erase_eq,erase_eq,map_sub,sub_sub_sub_cancel_left]
  dsimp only [cut]
  congr 1
  · unfold strips
    refine sum_congr rfl fun k _ => congrArg (· • b.front J s k) ?_
    refine sum_congr rfl fun j _ => congrArg (Book.entry D k j * ·) ?_
    change L (b.rear J s j * lift J z w y) =
      L (lift J z w (lift J w z (b.rear J s j) * y))
    rw [map_mul (lift J z w)]
    exact congrArg (fun p => L (p * lift J z w y)) (h j).symm
  simp only [strips,map_sum,map_smul,Function.comp_apply]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
