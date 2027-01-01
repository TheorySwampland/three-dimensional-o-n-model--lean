module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Change
public import UniqueCFT.Conformal.InversionGeometry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! A single translated lattice reflection works simultaneously for all off-origin legs. The tangent factors may differ between slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal

open Spherical
open Spherical.Atlas (change north north_norm openDomain factorAt)
open Spherical.Mixed (scale compose scale_compose)
open Selection.Letter.Period.Magnetic.Short (Cloud)
open Planar.Recovery.Letter.Restart.Symmetry (Signed point)
open QFTInfra.Foundation (Point)
open UniqueCFT (specialMap specialDenom sqLength)
open UniqueCFT.Kelvin (inv inv_inv)
open Finset Filter
open scoped Topology

variable {q : ℕ} {J : Type} [CommRing J] {K : Cloud q → J} {C : Fin q → ℝ → J}
    {x : Cloud q} {z z' : Atlas.Space}

def normalAxis : Point 2 := Pi.single 0 1
def signAxis : Signed (Fin 3) := ⟨1,![true,false,false]⟩

theorem normalAxis_dot (x : Point 2) : normalAxis ⬝ᵥ x = x 0 := by
  simp [normalAxis,dotProduct,Pi.single_apply]

theorem normalAxis_unit : sqLength normalAxis = 1 := by
  rw [sqLength,normalAxis_dot]
  exact Pi.single_eq_same _ _

theorem sign_reflect (x : Point 2) :
    (UniqueCFT.axisReflection normalAxis).mulVec x = point signAxis x := by
  rw [UniqueCFT.axisReflection_mulVec,normalAxis_dot]
  funext i
  change _ = Signed.twist Neg.neg (![true,false,false] i) (x i)
  fin_cases i <;> simp [Signed.twist,normalAxis]; ring

theorem pivot {x : Point 2} (hx : x ≠ 0) :
    specialMap normalAxis (x + normalAxis) = point signAxis (inv x) + -normalAxis := by
  rw [UniqueCFT.specialMap_translate normalAxis_unit hx,sign_reflect]
  rfl

structure Rule (K : Cloud q → J) (C : Fin q → ℝ → J) : Prop where
  one : ∀ i, C i 1 = 1
  mul : ∀ i a b, 0 < a → 0 < b → C i (a*b) = C i a * C i b
  shift : ∀ {x}, Function.Injective x → ∀ t : Point 2, K (fun i => x i + t) = K x
  cube : ∀ {x}, Function.Injective x → K (point signAxis ∘ x) = K x
  dilation : ∀ {x}, Function.Injective x → ∀ d : Critical.Spacing,
    (∏ i, C i d.val) * K (d.val • x) = K x
  special : ∀ {x}, Function.Injective x → ∀ b, (∀ i, 0 < specialDenom b (x i)) →
    (∏ i, C i (specialDenom b (x i))⁻¹) * K (specialMap b ∘ x) = K x

theorem Rule.invert (h : Rule K C) (hx : Function.Injective x) (ha : ∀ i, x i ≠ 0) :
    (∏ i, C i (factorAt (x i))) * K (inv ∘ x) = K x := by
  let y := fun i => x i + normalAxis
  have hy : Function.Injective y := fun _ _ he => hx (add_right_cancel he)
  have hd (i) : specialDenom normalAxis (y i) = sqLength (x i) :=
    UniqueCFT.specialDenom_translate_one normalAxis_unit _
  have hv : Function.Injective (inv ∘ x) :=
    (show Function.LeftInverse inv inv from inv_inv).injective.comp hx
  have hs := h.special hy normalAxis (fun i => by rw [hd]; exact UniqueCFT.sqLength_pos (ha i))
  have hm : specialMap normalAxis ∘ y =
      fun i => (point signAxis ∘ inv ∘ x) i + -normalAxis :=
    funext fun i => pivot (ha i)
  rw [hm,h.shift ((point signAxis).injective.comp hv),h.cube hv,
    show K y = K x from h.shift hx _] at hs
  simp only [hd,← UniqueCFT.radius_sq] at hs
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal
end
