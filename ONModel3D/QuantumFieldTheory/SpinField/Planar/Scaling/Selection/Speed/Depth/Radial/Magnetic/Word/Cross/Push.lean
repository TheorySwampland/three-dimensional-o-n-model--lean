module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Twin

/-! An exact finite pushforward is sufficient for every
conditional determinant test. This permits each deletion to use
its own restriction of the initial letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross

open WordJet (Direction)
open PowerSeries Finset
open scoped Classical

variable {Ω Ξ B A : Type} [Fintype Ω] [Fintype Ξ] [Fintype B] [Fintype A]
    {q : Ω → ℝ} {r : Ξ → ℝ} {u : Ω → Ξ} {b : Ω → B} {a : Ξ → A}

def Push (q : Ω → ℝ) (r : Ξ → ℝ) (u : Ω → Ξ) :=
  ∀ f : Ξ → ℝ, ∑ x, q x * f (u x) = ∑ y, r y * f y

namespace Push

theorem series (h : Push q r u) (f : Ξ → Direction) :
    ∑ x, C (q x) * f (u x) = ∑ y, C (r y) * f y := by
  ext k
  simp only [map_sum,coeff_C_mul]
  exact h fun y => coeff k (f y)

variable (h : Push q r u) (e : B ≃ A) (he : ∀ x, a (u x) = e (b x))

include h he

omit [Fintype B] [Fintype A] in
theorem base_eq (z : B) : base q b z = base r a (e z) := by
  have hv := h (fun y => if a y = e z then 1 else 0)
  simp only [base,sum_filter]
  simpa only [he,Equiv.apply_eq_iff_eq,mul_ite,mul_one,mul_zero] using hv

omit [Fintype B] [Fintype A] in
theorem row_eq (F : Ξ → Direction) (m : Ξ → ℝ) (z : B) :
    row q b (F ∘ u) (m ∘ u) z = row r a F m (e z) := by
  have hv := h.series (fun y => if a y = e z then C (m y) * F y else 0)
  simp only [row,sum_filter,Function.comp_apply,map_mul,mul_assoc]
  simpa only [he,Equiv.apply_eq_iff_eq,mul_ite,mul_zero] using hv

theorem determinant_eq (F : Ξ → Direction) (m H : Ξ → ℝ) :
    determinant q b (F ∘ u) (m ∘ u) (H ∘ u) = determinant r a F m H := by
  rw [row_formula,row_formula,← Equiv.sum_comp e]
  exact sum_congr rfl fun z _ => by
    rw [h.base_eq e he z,h.row_eq e he F m z,h.row_eq e he F H z,
      ← h.row_eq e he F (fun _ => 1) z,← h.row_eq e he F (fun x => m x * H x) z]
    rfl

end Push

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross
end
