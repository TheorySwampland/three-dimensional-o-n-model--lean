module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Width
public import ONModel3D.StatisticalMechanics.Cylinder.Direction.Cap

/-! The two moment inputs for the directional projection. The radius is tested before any division by it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter Real
open scoped Topology

variable {N L : ℕ+} {β ρ p c : ℝ} {r : ℕ}
open MeasureTheory
open Direction (layerMean)
open Stationary (law pair)

variable {a J t ε : ℝ} {m : ℕ}

def mass (N L : ℕ+) (β : ℝ) :=
  ∫ s, ‖layerMean s‖ ^ 2 ∂law N L β

def jump (N L : ℕ+) (β : ℝ) (m : ℕ) :=
  ∫ z, ‖layerMean z.1 - layerMean z.2‖ ^ 2 ∂pair N L β m

def Ordered (N : ℕ+) (β : ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ J : ℝ, 0 < J ∧
    ∀ᶠ L in widths, a ≤ mass N L β ∧ jump N L β 1 ≤ J / (L.val : ℝ)^2

def close (N L : ℕ+) (ε t : ℝ) : Set (Layer N L × Layer N L) :=
  {z | ε ≤ ‖layerMean z.1‖ ∧ ‖layerMean z.1 - layerMean z.2‖ ≤ t}

theorem measurable_close (N L : ℕ+) (ε t : ℝ) : MeasurableSet (close N L ε t) := by
  have h := Direction.continuous_mean (N := N) (L := L)
  exact (measurableSet_le measurable_const (h.comp continuous_fst).norm.measurable).inter
    (measurableSet_le ((h.comp continuous_fst).sub (h.comp continuous_snd)).norm.measurable
      measurable_const)

theorem jump_le (N L : ℕ+) (hβ : 0 ≤ β) (hm : 0 < m) :
    jump N L β m ≤ (m : ℝ) * jump N L β 1 :=
  Stationary.displacement_le hβ hm Direction.continuous_mean

theorem first (N L : ℕ+) (β : ℝ) (hm : 0 < m) :
    (∫ z, ‖layerMean z.1‖ ^ 2 ∂pair N L β m) = mass N L β :=
  Stationary.integral_fst β hm
    (show Measurable (fun s : Layer N L => ‖layerMean s‖ ^ 2) from
      (Direction.continuous_mean.norm.pow 2).measurable)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
