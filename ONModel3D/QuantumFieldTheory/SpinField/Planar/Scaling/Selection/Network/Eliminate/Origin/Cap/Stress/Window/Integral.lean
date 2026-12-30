module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Window.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Move
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Move

/-! Pull a compact window through both inversions. The intervening
translation has unit Jacobian. The kernel can be arbitrary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Window

open MeasureTheory Filter Critical QFTInfra.Foundation QFTInfra.CFT
open Planar.Stress.Multiple.Expansion.Window
open FirstZero.Ball (integrate)
open scoped Topology

/-- The two primary weights on the path through the translated inversion. -/
def factor (Δ S t : ℝ) (x : Point 2) : ℝ :=
  radius x ^ (2 * -Δ) * radius (inversion x + offset S t) ^ (2 * -Δ)

private theorem integral_shift {n : ℕ} (Δ : ℝ) (u : Point 2)
    (G : Config 2 n → ℝ) (f : Fin n → RealTest) :
    integrate G (placeTest Δ unitWidth u ∘ f) =
      integrate (fun x => G (x + fun _ => u)) f := by
  unfold integrate
  rw [← integral_add_right_eq_self (fun x : Config 2 n =>
    G x * ∏ i, (placeTest Δ unitWidth u ∘ f) i (x i)) (fun _ => u)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Function.comp_apply, placeTest_unit]

private theorem weight_pair (b : Block) (g : Config 2 b.n → ℝ) :
    (∫ x, weight b x * g x) = integrate g b.f := by
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

theorem integral_move {ι : Type} (A : Table ι) (Δ S : ℝ) (hA : A.compact)
    (hsupport : ∀ j k x, x ∈ tsupport ⇑((A.term j).f k) → S < radius x ∧ x 0 ≠ 0)
    (_hS : 0 < S) (t : ℝ) (j : ι) (g : Config 2 (A.term j).n → ℝ) :
    (∫ x, weight ((Cap.move A Δ S t).term j) x * g x) =
      ∫ x, weight (A.term j) x * ((∏ k, factor Δ S t (x k)) * g (Cap.transport S t ∘ x)) := by
  let f := (A.term j).f
  have hf := original_good A S hA hsupport j
  have hp := placed_good A Δ S hA hsupport t j
  rw [weight_pair (A.term j)]
  refine (weight_pair ((Cap.move A Δ S t).term j) g).trans ?_
  change integrate g (kelvin Δ ∘ (placeTest Δ unitWidth (offset S t) ∘
    (kelvin Δ ∘ f))) = _
  rw [(kelvin_acts Δ).integrate_pull g
        (placeTest Δ unitWidth (offset S t) ∘ (kelvin Δ ∘ f)) hp, integral_shift,
      (kelvin_acts Δ).integrate_pull _ f hf]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [FirstZero.Ball.pull, FirstZero.Ball.weight, factor, Finset.prod_mul_distrib, mul_assoc]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Window
end
