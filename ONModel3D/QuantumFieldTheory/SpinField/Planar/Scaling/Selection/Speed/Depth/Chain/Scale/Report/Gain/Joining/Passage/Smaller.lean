module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Link

/-! Lower the common floor without changing the laws, the moving
window or the positive scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage

open Filter MeasureTheory Reference
open Carrier.Spin.Run (Aligned)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Radial.Magnetic.Actual (Linked)
open Meet (PositiveScale)
open Reflect.Actual (Outcome)
open Report (layers Track)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m M : ℕ} {K : Channel (width m) A} {q : Letters A}
    {l l₀ : Filter ℕ} {w : ℕ → ℝ} {y : ℕ → Letters A} {Z : Detector A X}
    {φ : Group3 →* Equiv.Perm A} {r : Carrier.Tier.Route A (Word A m)} {κ : ℝ}
    {p : ℕ → ℤ → Letters A}

variable {b : ℝ}

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
theorem lower_of_le (hq : Lower q κ) (hb : 0 ≤ b) (hle : b ≤ κ) : Lower q b := by
  intro s a B hB
  exact le_trans (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hb hle s.card)) bot_le) (hq s a B hB)

omit [Nonempty A] in
theorem Sampling.smaller (h : Sampling K q l₀ w κ y) (hb : 0 < b) (hle : b ≤ κ) :
    Sampling K q l₀ w b y := by
  refine ⟨hb,h.fixed,fun v hv => lower_of_le (h.lower v hv) hb.le hle,h.speed,h.reserve,?_⟩
  intro r hr k
  have hx := h.track hr k
  exact ⟨fun n j => lower_of_le (hx.floor n j) hb.le hle,hx.limit,hx.push⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
