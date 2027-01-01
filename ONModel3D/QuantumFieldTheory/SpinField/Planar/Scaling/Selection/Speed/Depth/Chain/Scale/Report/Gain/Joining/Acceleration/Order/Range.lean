module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Transform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Approximation

/-! The spatial region can depend on the generation and
the number of iterations remaining. Its support test is
applied only to the chosen region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order

open Filter
open scoped Topology

open scoped NNReal ENNReal
open Finset Function

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n k j : ℕ} {P : ℕ → Set E} {Q : ℕ → Set F} {f g : ℝ → E}
open Acceleration.Bundle (Sheet get repeatAlong)
open Acceleration.Scalar (Hull embed extend)
variable {ι : Type} {a b : ι} {U : AddSubgroup (E × E)} {V : AddSubgroup (F × F)}
    {x y : ℂ → Hull (Sheet ι E)}


variable {M H J : ℕ} {C B D γ L s r : ℝ} {d : Data E F}
    {seed : ι → ℝ → F → E} {step : ℝ → E → E}
    {m m' : ℕ → Bool}


structure Range (E F : Type) [NormedAddCommGroup E] [NormedAddCommGroup F] where
  high : ℕ → ℕ → AddSubgroup (E × E)
  low : ℕ → ℕ → AddSubgroup (F × F)
  high_mono : ∀ {i j}, i ≤ j → ∀ n, high j n ≤ high i n
  low_mono : ∀ {i j}, i ≤ j → ∀ n, low j n ≤ low i n

namespace Range

variable (R : Range E F)

def region (a b : ι) :
    Region ℂ (Hull (Sheet ι E)) (Hull (Sheet ι F)) (Hull (Sheet ι E)) (Hull (Sheet ι F)) where
  low i j := link a b (R.low i j)
  high i j := link a b (R.high i j)
  low_mono h n := link_mono (R.low_mono h n)
  high_mono h n := link_mono (R.high_mono h n)

def Maps (A : E →L[ℝ] F) (U : AddSubgroup (E × E)) (V : AddSubgroup (F × F)) :=
  ∀ y ∈ U, (A y.1,A y.2) ∈ V

structure Laws (H J : ℕ) (d : Data E F) (f g : ℝ → F → E) (step : ℝ → E → E) : Prop where
  read : ∀ i ≤ H, ∀ j ≤ J, Maps (d.Q j) (R.high i j) (R.low i j)
  insert : ∀ i ≤ H, ∀ j ≤ J, Maps (d.S j) (R.low i j) (R.high i j)
  menu : ∀ i ≤ H, Maps d.J (R.low i 0) (R.high i 0)
  back : ∀ i < H, ∀ j < J, Maps (d.R j) (R.low (i+1) (j+1)) (R.low i j)
  linear : ∀ i < H, ∀ j < J, Maps (d.A j) (R.high (i+1) j) (R.high i (j+1))
  first : ∀ i < H, ∀ᶠ w : ℝ × F × F in 𝓝 0, w.2 ∈ R.low (i+1) 0 →
    (f w.1 w.2.1,g w.1 w.2.2) ∈ R.high i 0
  next : ∀ i < H, ∀ j < J, ∀ᶠ w : ℝ × E × E in 𝓝 0, w.2 ∈ R.high (i+1) j →
    (step w.1 w.2.1,step w.1 w.2.2) ∈ R.high i (j+1)

end Range


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order
end
