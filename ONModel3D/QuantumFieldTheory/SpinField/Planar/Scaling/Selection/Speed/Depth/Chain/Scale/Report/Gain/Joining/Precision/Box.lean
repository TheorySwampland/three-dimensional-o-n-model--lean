module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Contrast
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An estimate linear in the number of tested letters gives full
table precision on expanding boxes. The only constant chosen after
the slope is the prefactor of the geometric rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Reference
open Meet.Taylor (table)
open Joining.Transport (Near)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : ℕ → Letters A} {q : Letters A} {hp : ∀ i, Trace.Strict (μ i)}
    {hq : Trace.Strict q} {b : ℝ} {M : ℕ}

def Volume (hp : ∀ i, Trace.Strict (μ i)) (hq : Trace.Strict q) (b : ℝ) (M : ℕ) : Prop :=
  ∃ C > (0:ℝ), ∀ i : ℕ, ∀ S : Finset Site,
    Near (table (μ i) (hp i) S) (table q hq S) (C*S.card*((b^M)⁻¹)^i)

def Boxes (hp : ∀ i, Trace.Strict (μ i)) (hq : Trace.Strict q) (b : ℝ) (M : ℕ) : Prop :=
  ∀ D : ℝ, 0 ≤ D → ∃ C > (0:ℝ), ∀ i n : ℕ, n ≤ ⌈D*(1+(i:ℝ))⌉₊ →
    Near (table (μ i) (hp i) (box n)) (table q hq (box n)) (C*((b^M)⁻¹)^i)

theorem Volume.boxes (h : Volume hp hq b (M+1)) (hb : 1 < b) : Boxes hp hq b M := by
  obtain ⟨C,hC,hv⟩ := h
  intro D hD
  obtain ⟨K,hK,hbox⟩ := linear_box_card hb hD
  refine ⟨C*K,mul_pos hC hK,fun i n hn => Near.mono (hv i (box n)) ?_⟩
  have hb' : 0 < b := zero_lt_one.trans hb
  calc
    _ = C*(((box n).card:ℝ) * b⁻¹^i)*((b^M)⁻¹)^i := by
      rw [pow_succ,mul_inv_rev,mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbox i n hn) hC.le)
      (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
