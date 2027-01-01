module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Finite

/-! A stopped observation of a strictly positive weight gives a
full-support law. Keep the original partition sum separately so
the marginal and the price ratio use the same weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Physical.TreeLaw

open UniqueCFT.Report (Law)

variable {Ω Y : Type} [Fintype Ω] [Fintype Y]

def cell (w : Ω → ℝ) (r : Ω → Y) (y : Y) :=
  ∑ x, if r x = y then w x else 0

theorem cell_mean (w : Ω → ℝ) (r : Ω → Y) (f : Y → ℝ) :
    (∑ y, cell w r y * f y) = ∑ x, w x * f (r x) := by
  simp only [cell,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

variable (w : Ω → ℝ) (r : Ω → Y) (hw : ∀ x, 0 < w x) (hr : Function.Surjective r)

include hw hr in
omit [Fintype Y] in
theorem cell_pos (y : Y) : 0 < cell w r y := by
  obtain ⟨x,rfl⟩ := hr y
  exact sum_pos' (fun v _ => by split; exact (hw v).le; exact le_rfl)
    ⟨x,mem_univ _,by rw [ite_eq_left rfl]; exact hw x⟩

def table [Nonempty Ω] : Law Y where
  mass y := cell w r y / (∑ x, w x)
  positive y := div_pos (cell_pos w r hw hr y) (sum_pos (fun x _ => hw x) univ_nonempty)
  total := by
    have he : ∑ y, cell w r y = ∑ x, w x := by
      simpa only [mul_one] using cell_mean w r (fun _ => 1)
    rw [← sum_div,he,div_self (sum_pos (fun x _ => hw x) univ_nonempty).ne']

theorem table_mean [Nonempty Ω] (f : Y → ℝ) :
    (table w r hw hr).mean f = (∑ x, w x * f (r x)) / (∑ x, w x) := by
  simp only [Law.mean,table,div_mul_eq_mul_div,← sum_div,cell_mean]

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
