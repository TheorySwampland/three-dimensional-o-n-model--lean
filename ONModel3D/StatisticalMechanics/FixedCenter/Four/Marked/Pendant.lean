module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Marked.Definition

/-! With the applied field on the pendants only, the Ward sums and all
pointwise comparisons restrict to the pendant indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Marked

open Moderate

variable {T : Type} [Fintype T] {x A : Vertex T → ℝ} {B H : Vertex T → Vertex T → ℝ}
  {K : Matrix (Vertex T) (Vertex T) ℝ} {h : ℝ}

theorem Basic.pendant (p : Basic x A B H K (load h)) :
    Basic (fun i : T => x (.inr i)) (fun i => A (.inr i))
      (fun i j => B (.inr i) (.inr j)) (fun i j => H (.inr i) (.inr j))
      (Matrix.of fun i j => K (.inr i) (.inr j)) (fun _ => h) where
  x_nonneg i := p.x_nonneg _
  x_le i := p.x_le _
  A_lower i := p.A_lower _
  A_upper i := p.A_upper _
  B_nonneg i j := p.B_nonneg _ _
  B_symm i j := p.B_symm _ _
  B_diag i := p.B_diag _
  B_lower i j := p.B_lower _ _
  B_minor i j := p.B_minor _ _
  H_nonneg i j := p.H_nonneg _ _
  H_upper i j := p.H_upper _ _
  H_le i j := p.H_le _ _
  H_sum i := by simpa [Fintype.sum_sum_type, load] using p.H_sum (.inr i)
  K_nonneg i j := p.K_nonneg _ _
  K_le i j := p.K_le _ _
  K_symm i j := p.K_symm _ _
  K_sum i := by simpa [Fintype.sum_sum_type, load] using p.K_sum (.inr i)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Marked
end
