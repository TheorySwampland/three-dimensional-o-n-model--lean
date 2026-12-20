module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Product
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Decay

/-! The two Gaussian contributions near the two extremal values of the
walk symbol share one exponential remainder, ising-ii/random.md, lines 143–148. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk

open Real

theorem symbol_decay (p : Cube) (n : ℕ) :
    symbol p ^ (2*n) ≤ gaussianCube (47/144 * (n : ℝ)) id p +
      gaussianCube (47/144 * (n : ℝ)) (fun x => π - |x|) p +
        exp (-(47 : ℝ) / 576 * n) := by
  have ha (x : Angle) : |x.val| ≤ π := abs_le.mpr x.property
  rcases le_total 0 (symbol p) with hp | hp
  · refine (decay (ha p.1.1) (ha p.1.2) (ha p.2) hp n).trans ?_
    exact add_le_add (le_add_of_nonneg_right (exp_pos _).le) le_rfl
  · have hb (x : Angle) : |π - (|x.val|)| ≤ π := by
      rw [abs_of_nonneg (sub_nonneg.mpr (ha x))]
      exact sub_le_self _ (abs_nonneg _)
    have he : (cos (π - |p.1.1.val|) + cos (π - |p.1.2.val|) + cos (π - |p.2.val|)) / 3 =
        -symbol p := by
      simp only [cos_pi_sub, cos_abs, ← neg_add, neg_div, symbol]
    have h := decay (hb p.1.1) (hb p.1.2) (hb p.2) (he.symm ▸ neg_nonneg.mpr hp) n
    rw [he, (even_two_mul n).neg_pow] at h
    exact h.trans (add_le_add (le_add_of_nonneg_left (exp_pos _).le) le_rfl)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk
