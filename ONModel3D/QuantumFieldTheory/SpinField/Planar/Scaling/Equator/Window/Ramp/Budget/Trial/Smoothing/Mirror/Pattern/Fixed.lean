module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern.Cell

/-! The bound for prescribed active signs modulo the common sign.
Averaging each indicator over its sign orbit replaces the general
factor four per label by two, including for empty sets. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Twist

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {S T K L K' L' : Finset V} {x y : E → V} {J : E → ℝ} {δ : ℝ}
    {f g h k : V → V}

theorem fixed (hd : Disjoint S T) (hs : Affinity.Separate S T x y J) (hJ : 0 ≤ J)
    (hS : S.Nonempty) (hT : T.Nonempty) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (ho : ∀ a b : V → Circle, ∀ z : Circle,
      Affinity.even S T (graphWeight x y J) a (fun i => z * b i) ≤
        Real.exp δ * Affinity.even S T (graphWeight x y J) a b)
    (hf : ∀ i ∈ S, f i ∈ S) (hg : ∀ i ∈ S, g i ∈ S)
    (hh : ∀ i ∈ T, h i ∈ T) (hk : ∀ i ∈ T, k i ∈ T)
    (a b : V → Circle) (u v w z : V → Bool) :
    let F := evenCell K L u v
    let G := evenCell K' L' w z
    |pair S T x y J a b f g h k F G * (∫ t, graphWeight x y J t ∂XY.product V) -
      single S x y J a f g F * single T x y J b h k G| ≤
    (176 * Real.exp 11 * δ) * 2^(K.card+L.card+K'.card+L'.card) *
      (Pin.mass S x y J a f g * Pin.mass T x y J b h k) := by
  intro F G
  have hu := bound hd hs hJ hS hT hδ hδ' ho hf hg hh hk
    (evenCell_reads u v K L) (evenCell_symmetric u v K L)
    (evenCell_reads w z K' L') (evenCell_symmetric w z K' L') a b
  rw [cell_price,cell_price] at hu
  refine hu.trans_eq ?_
  simp only [pow_add]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern
