module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker.Normalization

/-! Finite products of bounded field observations remain integrable without any uniform bound on their pointwise sizes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Filter Finset MeasureTheory
open scoped Classical

variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y Z W : Ω → ℝ} {a b : ℝ}

def Capped (μ : Measure Ω) (X : Ω → ℝ) : Prop :=
  Measurable X ∧ ∃ C, ∀ᵐ ω ∂μ, |X ω| ≤ C

namespace Capped

theorem mul (hX : Capped μ X) (hY : Capped μ Y) : Capped μ (X * Y) := by
  obtain ⟨hx,C,hC⟩ := hX
  obtain ⟨hy,D,hD⟩ := hY
  refine ⟨hx.mul hy,C*D,?_⟩
  filter_upwards [hC,hD] with ω h₁ h₂
  rw [Pi.mul_apply,abs_mul]
  exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)

theorem scale (hX : Capped μ X) (a : ℝ) : Capped μ (a • X) := by
  obtain ⟨hx,C,hC⟩ := hX
  refine ⟨measurable_const.mul hx,|a| * C,?_⟩
  filter_upwards [hC] with ω hω
  rw [Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)

theorem square (hX : Capped μ X) : Capped μ (X^2) := by
  rw [sq]
  exact hX.mul hX

theorem product {S : Finset I} {f : I → Ω → ℝ} (h : ∀ i ∈ S, Capped μ (f i)) :
    Capped μ (fun ω => ∏ i ∈ S, f i ω) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨by simp [measurable_const],1,.of_forall fun _ => by simp⟩
  | @insert i S hi ih =>
    have he := (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))
    simp only [prod_insert hi]
    exact he

variable [IsFiniteMeasure μ]

theorem mem (hX : Capped μ X) : MemLp X 2 μ := by
  obtain ⟨hx,C,hC⟩ := hX
  exact MemLp.of_bound hx.aestronglyMeasurable C
    (hC.mono fun _ h => (Real.norm_eq_abs _).trans_le h)

theorem integrable (hX : Capped μ X) : Integrable X μ :=
  hX.mem.integrable one_le_two

end Capped

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
