module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar.Expense

/-! Choose the determinant cutoff and the ancestor accuracy after the fixed coefficient and moment orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar

open Critical Reference Finset Filter Real
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Magnetic.Word.Cross (gap Place)
open scoped Classical Topology

variable {j B m H t N k : ℕ} {u : Site} {C c : ℝ}


variable {f g : ℕ → ℝ}

open Screen (fee price bill)
open Grows (const)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

theorem grows_growth (d : ℕ) : Grows (growth d) :=
  ⟨fun _ => zero_le_one.trans (growth_one ..),d,Eventually.of_forall fun _ => le_rfl⟩

theorem gtimes (d j : ℕ) : growth d j * base j ^ d = 1 :=
  inv_mul_cancel₀ (pow_pos (base_pos _) _).ne'

theorem price_cutoff (hf : Grows f) (k h : ℕ) :
    ∃ n : ℕ, ∀ᶠ j in atTop, ∃ v > (0:ℝ),
      v*((k+1:ℝ)*(0+base j^n)) + f j/v^2 ≤ (base j^h)^2 := by
  obtain ⟨d,hd⟩ := ((const zero_le_two).mul (hf.mul ((grows_growth h).pow 2))).bound
  obtain ⟨n,hn⟩ := ((const zero_le_two).mul (((grows_growth d).mul
    (const (by positivity : 0 ≤ (k+1:ℝ)))).mul ((grows_growth h).pow 2))).bound
  refine ⟨n,?_⟩
  filter_upwards [hd,hn] with j hj he
  let v := growth d j
  have hv : 1 ≤ v := growth_one ..
  have hv₀ := zero_lt_one.trans_le hv
  have hx : 2 * (v*((k+1:ℝ)*(0+base j^n))) ≤ (base j^h)^2 := by
    have ht := (mul_le_mul_of_nonneg_right he (pow_pos (base_pos j) n).le).trans_eq (gtimes n j)
    rw [zero_add]
    change 2 * (v * ((k+1:ℝ)*base j^n)) ≤ _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (sq_nonneg (base j^h)) |>.trans_eq (one_mul _))
    rw [mul_right_comm _ (base j^n) ((base j^h)^2)]
    simp only [mul_assoc,← mul_pow,gtimes,one_pow,mul_one]
    exact le_rfl
  have hy : 2 * (f j/v^2) ≤ (base j^h)^2 := by
    rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hv₀),mul_comm ((base j^h)^2)]
    have ht : growth d j ≤ v^2 := by rw [sq]; exact le_mul_of_one_le_right hv₀.le hv
    have hu := mul_le_mul_of_nonneg_right (hj.trans ht) (sq_nonneg (base j^h))
    rw [mul_assoc,mul_assoc,← mul_pow,gtimes,one_pow,mul_one] at hu
    exact hu
  exact ⟨v,hv₀,by linarith only [hx,hy]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar
end
