module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Range

/-! Lift the registration and recurrence laws from the real
axis to every finite complex iteration. -/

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


namespace Range

variable [CompleteSpace E] {R : Range E F}
    (p : Scalar.Common M C B D γ L s r d seed step)

theorem localize (h : R.Laws H J d (seed a) (seed b) step)
    (h₀ : ∀ i, seed i 0 0 = 0) (hz : step 0 0 = 0)
    (hm : ∀ j < J, m j = m' j) :
    Locality (R.region a b) H J (p.curve.path.process m) (p.curve.path.process m') where
  mask := hm
  read i hi j hj := fun hxy => link_linear (d.Q j) (h.read i hi j hj) hxy
  insert i hi j hj := fun hxy => link_linear (d.S j) (h.insert i hi j hj) hxy
  menu i hi := fun hxy => link_linear d.J (h.menu i hi) hxy
  back i hi j hj := fun hxy => link_linear (d.R j) (h.back i hi j hj) hxy
  linear i hi j hj := fun hxy => link_linear (d.A j) (h.linear i hi j hj) hxy
  initial i hi := fun hxy => link_analytic p.first h₀ p.curve.seed_form (h.first i hi) hxy
  layer i hi j hj := fun hxy =>
    link_analytic p.later (fun _ => hz) p.curve.step_form (h.next i hi j hj) hxy

end Range


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order
end
