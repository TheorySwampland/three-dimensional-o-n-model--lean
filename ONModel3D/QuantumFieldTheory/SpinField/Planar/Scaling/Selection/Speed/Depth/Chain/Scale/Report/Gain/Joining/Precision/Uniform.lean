module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Box
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Keep the constants visible along a family of stationary trials.
The family's parameter set, laws and base precede the box slope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Reference
open Meet.Taylor (table)
open Joining.Transport (Near)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : ℕ → Letters A} {q : Letters A} {hp : ∀ i, Trace.Strict (μ i)}
    {hq : Trace.Strict q} {b C D K : ℝ} {M : ℕ}

def VolumeAt (hp : ∀ i, Trace.Strict (μ i)) (hq : Trace.Strict q) (b : ℝ) (M : ℕ) (C : ℝ) : Prop :=
  ∀ i : ℕ, ∀ S : Finset Site,
    Near (table (μ i) (hp i) S) (table q hq S) (C*S.card*((b^M)⁻¹)^i)

def BoxesAt (hp : ∀ i, Trace.Strict (μ i)) (hq : Trace.Strict q) (b : ℝ) (M : ℕ) (D C : ℝ) : Prop :=
  ∀ i n : ℕ, n ≤ ⌈D*(1+(i:ℝ))⌉₊ →
    Near (table (μ i) (hp i) (box n)) (table q hq (box n)) (C*((b^M)⁻¹)^i)

theorem Boxes.at (h : VolumeAt hp hq b (M+1) C) (hC : 0 ≤ C) (hb : 1 < b)
    (hk : ∀ i n : ℕ, n ≤ ⌈D*(1+(i:ℝ))⌉₊ → ((box n).card:ℝ) * b⁻¹^i ≤ K) :
    BoxesAt hp hq b M D (C*K) := by
  intro i n hn
  refine Near.mono (h i (box n)) ?_
  have hb' : 0 < b := zero_lt_one.trans hb
  calc
    _ = C*(((box n).card:ℝ) * b⁻¹^i)*((b^M)⁻¹)^i := by
      rw [pow_succ,mul_inv_rev,mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hk i n hn) hC)
      (by positivity)

variable {ι : Type*} {P : ι → ℕ → Letters A} {Q : ι → Letters A}
    {hP : ∀ y i, Trace.Strict (P y i)} {hQ : ∀ y, Trace.Strict (Q y)}

def Uniform (hP : ∀ y i, Trace.Strict (P y i)) (hQ : ∀ y, Trace.Strict (Q y))
    (b : ℝ) (M : ℕ) : Prop :=
  ∀ D : ℝ, 0 ≤ D → ∃ C > (0:ℝ), ∀ y, BoxesAt (hP y) (hQ y) b M D C

theorem uniform (h : ∀ y, VolumeAt (hP y) (hQ y) b (M+1) C) (hC : 0 < C) (hb : 1 < b) :
    Uniform hP hQ b M := by
  intro D hD
  obtain ⟨K,hK,hk⟩ := linear_box_card hb hD
  exact ⟨C*K,mul_pos hC hK,fun y => Boxes.at (h y) hC.le hb hk⟩

theorem Uniform.boxes (h : Uniform hP hQ b M) (y : ι) : Boxes (hP y) (hQ y) b M := by
  intro D hD
  obtain ⟨K,hK,hk⟩ := h D hD
  exact ⟨K,hK,hk y⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
