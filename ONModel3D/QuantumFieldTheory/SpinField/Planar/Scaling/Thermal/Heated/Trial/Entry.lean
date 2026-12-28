module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Trial.Maximum

/-! The two replacement formulas use common coefficients. Their
heat windows may be tested at different points, including different
points along the same derivative stencil. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Trial

open Heat Set

structure Entry (good : ℝ → Prop) (m : ℕ) (c X Y : Fin m → ℝ)
    (U A d e P R B E : ℝ) : Prop where
  size : |U| + |A| ≤ P
  cost : ∑ j, |c j| ≤ B
  first : |d - ∑ j, c j * X j| ≤ R
  second : |e - ∑ j, c j * Y j| ≤ R
  window : ∀ j, ∃ v, good v ∧ |Y j * U - A * X j| ≤ |v| + E/4
  remainder : P * R ≤ B * (E/2)

def Path (good : ℝ → Prop) (U A : ℝ → ℝ) (a B E : ℝ) : Prop :=
  ∃ m : ℕ, ∀ r ∈ Icc a 1, ∃ d e c X Y P R,
    HasDerivWithinAt U d (Icc a 1) r ∧ HasDerivWithinAt A e (Icc a 1) r ∧
    Entry good m c X Y (U r) (A r) d e P R B E

variable {good : ℝ → Prop} {m : ℕ} {c X Y : Fin m → ℝ} {d e P R B E L a : ℝ}

theorem Entry.jet {U A : ℝ} (h : Entry good m c X Y U A d e P R B E)
    (hL : ∀ v, good v → |v| ≤ |L| + E/4) :
    Jet m c X Y U A d e P R B L E := by
  refine ⟨h.size,h.cost,h.first,h.second,fun j => ?_,h.remainder⟩
  obtain ⟨v,hv,hj⟩ := h.window j
  exact hj.trans ((add_le_add_left (hL v hv) _).trans_eq (by ring))

theorem Path.derivative {U A : ℝ → ℝ} (h : Path good U A a B E)
    (hL : ∀ v, good v → |v| ≤ |L| + E/4) :
    ∃ m, Terminal.Derivative U A a B L E m := by
  obtain ⟨m,hm⟩ := h
  refine ⟨m,fun r hr => ?_⟩
  obtain ⟨d,e,c,X,Y,P,R,hd,he,hj⟩ := hm r hr
  exact ⟨d,e,c,X,Y,P,R,hd,he,hj.jet hL⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Trial
