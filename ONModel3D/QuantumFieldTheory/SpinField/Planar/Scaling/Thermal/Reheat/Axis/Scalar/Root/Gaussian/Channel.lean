module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Channel
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Channel

/-! The Gaussian grid channels share uniform control on each
actual free law in the moving temperature band. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian

open Critical QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh

private theorem variance_weight (W : Grid.Window) (d : Length.Band) {k ℓ u : ℝ}
    (hk : 4 ≤ k) (hℓ : 4 ≤ ℓ) (hu : u ≤ 2) (g : SpinGroup 3) (z : Point 2)
    (b : Option Posterior.Axis) (s : Finset Site) :
    Signal.variance (XY.freeState d) s (W.weight (XY.freeState d) k ℓ g u z b) ≤
      27 * W.price k^2 := by
  classical
  let w := W.weight (XY.freeState d) k ℓ g u z b
  let t := s.filter (fun x => w x ≠ 0)
  rw [Grid.variance_trim]
  rcases t.eq_empty_or_nonempty with ht | ⟨x₀,hx₀⟩
  · change Signal.variance (XY.freeState d) t w ≤ _
    simp only [ht,Signal.variance,Finset.sum_empty]
    positivity
  have hn (x : Site) (hx : x ∈ t) : ‖Grid.embed x - z‖ ≤ ℓ/2 :=
    W.weight_support hk hℓ (Finset.mem_filter.mp hx).2
  refine variance_le_of_box d (x₀ := x₀) (by linarith : 1 ≤ ℓ)
    (W.price_pos (by linarith : 1 ≤ k)).le ?_ (fun x _ =>
      W.weight_le (XY.freeState d) (by linarith) ℓ g hu z b x)
  intro x hx
  apply Grid.mem_box_floor (by linarith : 0 ≤ ℓ)
  rw [← Grid.norm_embed,Grid.embed_sub,← sub_sub_sub_cancel_right (Grid.embed x) (Grid.embed x₀) z]
  exact (norm_sub_le _ _).trans ((add_le_add (hn x hx) (hn x₀ hx₀)).trans_eq (by ring))

theorem controlled_channel (W : Grid.Window) (d : Length.Band) (r : ℕ) {k ℓ u : ℝ}
    (hk : 4 ≤ k) (hℓ : 4 ≤ ℓ) (hu : u ≤ 2) (g : SpinGroup 3) (z : Point 2)
    (b : Option Posterior.Axis) (i : Fin 2) :
    Posterior.Controlled (XY.freeState d) (Signal.rate (27 * W.price k^2))
      (max 2 (27 * W.price k^2)) (W.channel (XY.freeState d) r k ℓ g u z b i) :=
  controlled_field d (variance_weight W d hk hℓ hu g z b (box r)) i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian
