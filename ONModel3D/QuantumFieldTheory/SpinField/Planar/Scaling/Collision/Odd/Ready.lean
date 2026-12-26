module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Cost

/-! All geometric and analytic data needed to bound a fixed tail of
the stack. External words and their remote radius are still free. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open Collision.Ring (Stack Capacity factor)

structure Ready (ν : State) (z : UnitFn) (Δ C M T η H ε : ℝ) (S : Stack) : Prop where
  regular : Regular ν z Δ
  grid : GridLimit ν z (powerKernel Δ)
  capacity : Capacity ν z Δ C M
  nonneg : 0 ≤ T
  valid : S.Valid Δ C M T η
  centered : Centered S H ε

theorem Ready.pos {ν : State} {z : UnitFn} {Δ C M T η H ε : ℝ} {S : Stack}
    (h : Ready ν z Δ C M T η H ε S) : 0 < H := by
  linarith only [h.centered.pos,h.centered.small]

theorem normal_pos (Δ : ℝ) {B : ℝ} (hB : 0 < B) (k : ℕ) : 0 < normal Δ B k :=
  pow_pos (Ring.factor_pos Δ hB) _

open Collision.Ring (Gauge Control CapacityAt homogeneous)

structure ReadyAt (ν : State) (z : UnitFn) (Γ : Gauge) (C M T η H ε : ℝ) (S : Stack) : Prop where
  control : Control ν z Γ
  capacity : CapacityAt ν z Γ C M
  nonneg : 0 ≤ T
  valid : S.ValidAt Γ C M T η
  centered : Centered S H ε

variable {ν : State} {z : UnitFn} {Γ : Gauge} {Δ C M T η H ε : ℝ} {S : Stack}

theorem ReadyAt.pos (h : ReadyAt ν z Γ C M T η H ε S) : 0 < H := by
  linarith only [h.centered.pos,h.centered.small]

theorem normal_pos_at (Γ : Gauge) {B : ℝ} (hB : 0 < B) (k : ℕ) : 0 < normalAt Γ B k :=
  pow_pos (Γ.pos hB) _

theorem Ready.general (h : Ready ν z Δ C M T η H ε S) :
    ReadyAt ν z (homogeneous Δ) C M T η H ε S :=
  ⟨h.regular.control h.grid,h.capacity.general,h.nonneg,h.valid.general,h.centered⟩

theorem ReadyAt.original (h : ReadyAt ν z (homogeneous Δ) C M T η H ε S)
    (hr : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ)) :
    Ready ν z Δ C M T η H ε S :=
  ⟨hr,hg,h.capacity.original,h.nonneg,h.valid.original,h.centered⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
end
