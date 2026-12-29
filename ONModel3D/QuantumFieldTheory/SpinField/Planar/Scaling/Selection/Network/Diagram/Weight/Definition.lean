module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Table
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The endpoint and mark weights absorb the raw moment bound. The
remaining exponential factor implements the change of table width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Weight

variable {A B C₀ C η : ℝ}

def Bound (C₀ : ℝ) (U : Graph A B → ℝ) : Prop :=
  ∀ ω, |U ω| ≤ C₀ ^ endpoints ω.1 * (B⁻¹) ^ (20 * marks ω.1)

def amplitude (C : ℝ) (ω : Graph A B) : ℝ :=
  (C⁻¹) ^ endpoints ω.1 * B ^ (10 * marks ω.1)

def weight (C η : ℝ) (ω : Graph A B) : ℝ :=
  amplitude C ω * Real.exp (-η * cost ω)

theorem measurable_amplitude (C : ℝ) : Measurable (amplitude (A := A) (B := B) C) :=
  measurable_graph fun s => by
    unfold amplitude
    exact measurable_const (a := (C⁻¹) ^ endpoints s * B ^ (10 * marks s))

theorem measurable_weight (C η : ℝ) : Measurable (weight (A := A) (B := B) C η) :=
  (measurable_amplitude C).mul ((measurable_const.mul measurable_cost).exp)

theorem amplitude_nonneg (hC : 0 ≤ C) (hB : 0 ≤ B) (ω : Graph A B) :
    0 ≤ amplitude C ω := by
  unfold amplitude
  positivity

theorem weight_nonneg (hC : 0 ≤ C) (hB : 0 ≤ B) (ω : Graph A B) :
    0 ≤ weight C η ω :=
  mul_nonneg (amplitude_nonneg hC hB ω) (Real.exp_pos _).le

theorem amplitude_mul_bound (hC₀ : 0 < C₀) (hC : C₀ ≤ C) (hB : 1 ≤ B)
    {U : Graph A B → ℝ} (hb : Bound C₀ U) (ω : Graph A B) :
    amplitude C ω * |U ω| ≤ 1 := by
  have hCp : 0 < C := hC₀.trans_le hC
  have hBp : 0 < B := zero_lt_one.trans_le hB
  let e := endpoints ω.1
  let m := marks ω.1
  have hRatio : (C₀ / C) ^ e ≤ 1 :=
    pow_le_one₀ (div_nonneg hC₀.le hCp.le) ((div_le_one hCp).mpr hC)
  have hInv : (B⁻¹) ^ (10 * m) ≤ 1 :=
    pow_le_one₀ (inv_nonneg.mpr hBp.le) (inv_le_one_of_one_le₀ hB)
  have hPower : B ^ (10 * m) * (B⁻¹) ^ (20 * m) = (B⁻¹) ^ (10 * m) := by
    rw [show 20 * m = 10 * m + 10 * m by omega, pow_add, ← mul_assoc,
      ← mul_pow, mul_inv_cancel₀ hBp.ne', one_pow, one_mul]
  calc
    _ ≤ amplitude C ω * (C₀ ^ e * (B⁻¹) ^ (20 * m)) :=
      mul_le_mul_of_nonneg_left (hb ω) (amplitude_nonneg hCp.le hBp.le ω)
    _ = (C₀ / C) ^ e * (B ^ (10 * m) * (B⁻¹) ^ (20 * m)) := by
      change C⁻¹ ^ e * B ^ (10 * m) * (C₀ ^ e * B⁻¹ ^ (20 * m)) = _
      rw [div_pow, div_eq_mul_inv, inv_pow]
      ring
    _ ≤ 1 := by
      rw [hPower]
      exact (mul_le_of_le_one_left (pow_nonneg (inv_nonneg.mpr hBp.le) _) hRatio).trans hInv

theorem abs_weight_mul_le (hC₀ : 0 < C₀) (hC : C₀ ≤ C) (hB : 1 ≤ B)
    {U : Graph A B → ℝ} (hb : Bound C₀ U) (ω : Graph A B) :
    |weight C η ω * U ω| ≤ Real.exp (-η * cost ω) := by
  rw [abs_mul, abs_of_nonneg (weight_nonneg (hC₀.le.trans hC) (zero_le_one.trans hB) ω)]
  calc
    _ = (amplitude C ω * |U ω|) * Real.exp (-η * cost ω) := by
      unfold weight
      ring
    _ ≤ _ := mul_le_of_le_one_left (Real.exp_pos _).le (amplitude_mul_bound hC₀ hC hB hb ω)

def table (hC₀ : 0 < C₀) (hC : C₀ ≤ C) (hB : 1 ≤ B) (hη : 0 ≤ η)
    (U : Graph A B → ℝ) (hU : Measurable U) (hb : Bound C₀ U) : Table.Map (Graph A B) :=
  Table.ofBound (fun ω => weight C η ω * U ω) ((measurable_weight C η).mul hU) 1 fun ω =>
    (Real.norm_eq_abs _).le.trans ((abs_weight_mul_le hC₀ hC hB hb ω).trans
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη) (cost_nonneg ω))))

@[simp] theorem table_apply (hC₀ : 0 < C₀) (hC : C₀ ≤ C) (hB : 1 ≤ B) (hη : 0 ≤ η)
    (U : Graph A B → ℝ) (hU : Measurable U) (hb : Bound C₀ U) (ω : Graph A B) :
    table hC₀ hC hB hη U hU hb ω = weight C η ω * U ω := rfl

theorem norm_table_le (hC₀ : 0 < C₀) (hC : C₀ ≤ C) (hB : 1 ≤ B) (hη : 0 ≤ η)
    (U : Graph A B → ℝ) (hU : Measurable U) (hb : Bound C₀ U) :
    ‖table hC₀ hC hB hη U hU hb‖ ≤ 1 := by
  apply (Table.norm_le zero_le_one).mpr
  intro ω
  rw [table_apply, Real.norm_eq_abs]
  exact (abs_weight_mul_le hC₀ hC hB hb ω).trans
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη) (cost_nonneg ω)))

theorem relax_table {θ : ℝ} (hC₀ : 0 < C₀) (hC : C₀ ≤ C) (hB : 1 ≤ B)
    (hη : 0 ≤ η) (hηθ : η ≤ θ)
    (U : Graph A B → ℝ) (hU : Measurable U) (hb : Bound C₀ U) :
    Table.relax cost cost_nonneg measurable_cost η θ (table hC₀ hC hB hη U hU hb) =
      table hC₀ hC hB (hη.trans hηθ) U hU hb := by
  ext ω
  rw [Table.relax_apply_of_le _ _ _ hηθ, table_apply, table_apply]
  unfold weight
  calc
    _ = (Real.exp (-(θ - η) * cost ω) * Real.exp (-η * cost ω)) *
        (amplitude C ω * U ω) := by ring
    _ = _ := by
      rw [← Real.exp_add, show -(θ - η) * cost ω + -η * cost ω = -θ * cost ω by ring]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Weight
end
