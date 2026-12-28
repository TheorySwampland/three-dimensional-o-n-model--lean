module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin.Gather
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin.Quarter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Signed

/-! The unsigned endpoint comparison and the two-color correction
share the same even rotation cost, with arbitrary sign mergers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Affinity

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {S T : Finset V} {x y : E → V} {J : E → ℝ} {L : ℝ}
    {W : (V → Circle) → ℝ}

variable {f g h k : V → V} {i j i' j' : V}

theorem comparison
    (hd : Disjoint S T) (hs : Separate S T x y J)
    (hJ : 0 ≤ J) (hL : 0 ≤ L) (hor : Rotates S T (graphWeight x y J) L)
    (hS : S.Nonempty) (hT : T.Nonempty)
    (_hf : ∀ i ∈ S, f i ∈ S) (hg : ∀ i ∈ S, g i ∈ S)
    (_hh : ∀ i ∈ T, h i ∈ T) (hk : ∀ i ∈ T, k i ∈ T)
    (a b : V → Circle) :
    let Z := ∫ z, graphWeight x y J z ∂XY.product V
    let P := total S T x y J a b f g h k
    let Q := mass S x y J a f g * mass T x y J b h k
    P*Z ≤ Real.exp (10*L) * Q ∧ Q ≤ Real.exp (10*L) * (P*Z) := by
  refine gather f g h k x y J S T ?_ a b
  intro c d
  have hu := Affinity.signed hd hs hJ hL hor hS hT (single hd hJ hL hor)
    (single hd.symm hJ hL (hor.swap hd)) hg hk c d
  exact hu

theorem deviation
    (hd : Disjoint S T) (hs : Separate S T x y J)
    (hJ : 0 ≤ J) (hL : 0 ≤ L) (hor : Rotates S T (graphWeight x y J) L)
    (hS : S.Nonempty) (hT : T.Nonempty)
    (hf : ∀ i ∈ S, f i ∈ S) (hg : ∀ i ∈ S, g i ∈ S)
    (hh : ∀ i ∈ T, h i ∈ T) (hk : ∀ i ∈ T, k i ∈ T)
    (a b : V → Circle) :
    |total S T x y J a b f g h k * (∫ z, graphWeight x y J z ∂XY.product V) -
      mass S x y J a f g * mass T x y J b h k| ≤
      (Real.exp (10*L) - 1) * (mass S x y J a f g * mass T x y J b h k) := by
  obtain ⟨hu,hl⟩ := comparison hd hs hJ hL hor hS hT hf hg hh hk a b
  exact difference (by positivity) hu hl

theorem estimate
    (hd : Disjoint S T) (hs : Separate S T x y J)
    (hJ : 0 ≤ J) (hL : 0 ≤ L) (hor : Rotates S T (graphWeight x y J) L)
    (hS : S.Nonempty) (hT : T.Nonempty)
    (hf : ∀ i ∈ S, f i ∈ S) (hg : ∀ i ∈ S, g i ∈ S)
    (hh : ∀ i ∈ T, h i ∈ T) (hk : ∀ i ∈ T, k i ∈ T)
    (hi : i ∈ S) (hj : j ∈ S) (hi' : i' ∈ T) (hj' : j' ∈ T) (a b : V → Circle) :
    |total S T x y J a b f g h k * (∫ z, graphWeight x y J z ∂XY.product V) -
      mass S x y J a f g * mass T x y J b h k| +
      |word S T x y J a b f g h k i j i' j'| * (∫ z, graphWeight x y J z ∂XY.product V) ≤
      (Real.exp (11*L) - 1) * (mass S x y J a f g * mass T x y J b h k) := by
  obtain ⟨hu,hl⟩ := comparison hd hs hJ hL hor hS hT hf hg hh hk a b
  have he := word_le hd hs hJ hL hor hf hg hh hk hi hj hi' hj' a b
  have hz := total_pos (continuous_graphWeight x y J) (graphWeight_pos _ _ _)
  exact add_word hL hu hl ((mul_le_mul_of_nonneg_right he hz.le).trans_eq (mul_assoc ..))

theorem control : Control := by
  intro V E _ _ _ S T x y J L f g h k i j i' j'
  exact estimate (x := x) (y := y) (f := f) (g := g) (h := h) (k := k)
    (i := i) (j := j) (i' := i') (j' := j')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin
