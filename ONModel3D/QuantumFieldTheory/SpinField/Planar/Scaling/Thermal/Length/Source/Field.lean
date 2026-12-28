module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Front

/-! The single-root test on a physical graph with a field on S.
Only visits before the first contact with the field are counted.
A reduced field clock is allowed in order to use one fixed graph
throughout the small-field limit. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source

open NonGaussian NonGaussian.Bridge

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

def Field (G : Bridge.Graph V E) (q : V → ℝ) (a : V) (S : Finset V)
    (A B : V → Prop) (level Y : ℝ) : Prop :=
  ∀ t : ℝ, ∀ ht : 0 ≤ t, ∀ v : ℝ, 0 < v → v ≤ 1 → ∀ f : ℝ, 0 < f →
    f ≤ level * Real.sqrt v →
    (∀ x, B x → response (Weak.ghost G S ht) (table q v) (some x) none ≤ f) →
    (Weak.reach (Weak.ghost G S ht) (table q v) (some a) none (physical A)).toReal * level^2 ≤
      Y * f

variable {G : Bridge.Graph V E} {a : V} {S : Finset V} {A B : V → Prop} {level Y : ℝ}

omit [Fintype V] [DecidableEq V] in
theorem table_one : table (1 : V → ℝ) 1 = 1 := by
  funext x
  cases x <;> rfl

theorem Field.one (h : Field G 1 a S A B level Y) (t : ℝ) (ht : 0 ≤ t) (f : ℝ)
    (hf : 0 < f) (hu : f ≤ level) (hm : ∀ x, B x → Ring.Patch.magnet G x S t ≤ f) :
    (Weak.reach (Weak.ghost G S ht) 1 (some a) none (physical A)).toReal * level^2 ≤
      Y * f := by
  have he := h t ht 1 one_pos le_rfl f hf
  rw [table_one,Real.sqrt_one,mul_one] at he
  exact he hu fun x hx => (Weak.response_ghost G S ht x).trans_le (hm x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source
