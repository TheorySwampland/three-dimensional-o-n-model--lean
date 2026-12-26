module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Aligned
public import Mathlib.Tactic.LinearCombination

/-! Coordinates of the simultaneous spin rotation and its invariance for the original interaction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation

open Finset MeasureTheory Real
open Four.Stream (Graph Base World Snapshot Center Index now)
open LeeYang (prior)
open Leaf (Side corner)
open scoped ENNReal ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} (G : Graph N V E)

open LayerBridge.Capacity (turn_measurePreserving exchange turn_apply)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)

theorem pair {a b : Fin N} (hab : a ≠ b) (θ : ℝ) (σ : V → Spin N) (i : V) :
    (LayerBridge.Capacity.turn a b (fun _ => 1) θ σ i).val a =
      cos θ * (σ i).val a - sin θ * (σ i).val b ∧
    (LayerBridge.Capacity.turn a b (fun _ => 1) θ σ i).val b =
      sin θ * (σ i).val a + cos θ * (σ i).val b := by
  obtain ⟨h₁,h₂⟩ := Large.Radial.turn_solve hab θ σ i
  constructor
  · linear_combination cos θ * h₁ - sin θ * h₂ -
      (LayerBridge.Capacity.turn a b (fun _ => 1) θ σ i).val a * sin_sq_add_cos_sq θ
  · linear_combination sin θ * h₁ + cos θ * h₂ -
      (LayerBridge.Capacity.turn a b (fun _ => 1) θ σ i).val b * sin_sq_add_cos_sq θ

theorem swing_a (θ : ℝ) (σ : V → Spin N) (i : V) :
    (swing G θ σ i).val G.a = cos θ * (σ i).val G.a - sin θ * (σ i).val G.c := by
  rw [swing, (pair G.axes.ac _ _ _).1,
    LayerBridge.Capacity.turn_other G.axes.ab G.axes.ad,
    LayerBridge.Capacity.turn_other G.axes.bc.symm G.axes.cd]

theorem swing_b (θ : ℝ) (σ : V → Spin N) (i : V) :
    (swing G θ σ i).val G.b = cos θ * (σ i).val G.b - sin θ * (σ i).val G.d := by
  rw [swing, LayerBridge.Capacity.turn_other G.axes.ab.symm G.axes.bc, (pair G.axes.bd _ _ _).1]

theorem swing_c (θ : ℝ) (σ : V → Spin N) (i : V) :
    (swing G θ σ i).val G.c = sin θ * (σ i).val G.a + cos θ * (σ i).val G.c := by
  rw [swing, (pair G.axes.ac _ _ _).2,
    LayerBridge.Capacity.turn_other G.axes.ab G.axes.ad,
    LayerBridge.Capacity.turn_other G.axes.bc.symm G.axes.cd]

theorem swing_d (θ : ℝ) (σ : V → Spin N) (i : V) :
    (swing G θ σ i).val G.d = sin θ * (σ i).val G.b + cos θ * (σ i).val G.d := by
  rw [swing, LayerBridge.Capacity.turn_other G.axes.ad.symm G.axes.cd.symm,
    (pair G.axes.bd _ _ _).2]

theorem swing_other (θ : ℝ) (σ : V → Spin N) (i : V) {k : Fin N}
    (ha : k ≠ G.a) (hb : k ≠ G.b) (hc : k ≠ G.c) (hd : k ≠ G.d) :
    (swing G θ σ i).val k = (σ i).val k := by
  rw [swing, LayerBridge.Capacity.turn_other ha hc, LayerBridge.Capacity.turn_other hb hd]

theorem turn_other (θ : ℝ) (q : Base N V E) (i : V) {k : Fin N}
    (ha : k ≠ G.a) (hb : k ≠ G.b) (hc : k ≠ G.c) (hd : k ≠ G.d) :
    ((turn G θ q).1 i).val k = (q.1 i).val k :=
  swing_other G θ q.1 i ha hb hc hd

theorem A_true (θ : ℝ) (q : Base N V E) (i : V) :
    G.A (turn G θ q).1 i true =
      (cos θ : ℂ) * G.A q.1 i true - (sin θ : ℂ) * G.A q.1 i false := by
  simp only [Stream.Graph.A, turn, coord, Bool.false_eq_true, ↓reduceIte, swing_a, swing_b,
    Complex.ofReal_sub, Complex.ofReal_mul]
  ring

theorem A_false (θ : ℝ) (q : Base N V E) (i : V) :
    G.A (turn G θ q).1 i false =
      (sin θ : ℂ) * G.A q.1 i true + (cos θ : ℂ) * G.A q.1 i false := by
  simp only [Stream.Graph.A, turn, coord, Bool.false_eq_true, ↓reduceIte, swing_c, swing_d,
    Complex.ofReal_add, Complex.ofReal_mul]
  ring

theorem continuous_swing : Continuous (Function.uncurry (swing G)) :=
  (LayerBridge.Capacity.continuous_turn G.a G.c (fun _ : V => 1)).comp
    (continuous_fst.prodMk (LayerBridge.Capacity.continuous_turn G.b G.d (fun _ => 1)))

theorem swing_preserving [Fintype V] (θ : ℝ) :
    MeasurePreserving (swing G θ) (prior V N) (prior V N) :=
  (turn_measurePreserving G.a G.c (fun _ : V => 1) θ).comp
    (turn_measurePreserving G.b G.d (fun _ => 1) θ)

theorem exchange_swing [Fintype E] (θ : ℝ) (σ : V → Spin N) :
    G.H (swing G θ σ) = G.H σ := by
  simp only [Stream.Graph.H, exchange, swing, turn_apply, LinearIsometryEquiv.inner_map_map]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation
end
