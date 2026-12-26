module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint.Pool

/-! At most one source branch per center carries a nonzero tilt. The
product moment is therefore bounded by one envelope per center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint

open MeasureTheory Finset Four.Stream
open scoped ComplexConjugate ENNReal

variable {m : ℕ} {s Δ β t p B : ℝ} {A C D : ℂ}

variable {N : ℕ+} {V E : Type} [Fintype E] (G : Graph N V E) {u : E → ℝ}
  (r : Base N V E)

omit [Fintype E] in
theorem vertex_le (i : Branch E) : ‖vertex G r i‖ ≤ 1 := by
  unfold vertex Graph.A
  split
  · exact Trace.norm_coord_le G.axes.ab _
  · exact Trace.norm_coord_le G.axes.cd _

omit [Fintype E] in
theorem bias_le (hu : ∀ e, |u e| ≤ 1) (i : Branch E) : |bias u i| ≤ 1 := by
  unfold bias Chain.shift
  split_ifs
  · exact hu _
  all_goals simp

def branchCap (p s : ℝ) (i : Branch E) :=
  if i.1.2 then envelope p s (center r i) else 1

theorem branchCap_prod (p s : ℝ) : ∏ i, branchCap r p s i = cover p s r := by
  simp only [branchCap, center, cover, Fintype.prod_prod_type, Fintype.prod_bool,
    ite_true, Bool.false_eq_true, ite_false, mul_one]

omit [Fintype E] in
theorem moment_branch (hu : ∀ e, |u e| ≤ 1) (hp : 0 ≤ p) (hs : 0 ≤ s) (i : Branch E) :
    (∫ Z, ‖q (bias u i) (vertex G r i) (center r i) Z‖ ^ p ∂law s (G.drift r i)) ≤
      branchCap r p s i := by
  unfold branchCap
  split
  · exact moment_le hp (bias_le hu i) (vertex_le G r i) _ hs
  · have hb : bias u i = 0 := by
      unfold bias Chain.shift
      simp [*]
    simp [hb, q_zero]

theorem mark_rpow (u : E → ℝ) (Y : Branch E → ℂ) (p : ℝ) :
    ‖mark G u r Y‖ ^ p =
      ∏ i : Branch E, ‖q (bias u i) (vertex G r i) (center r i) (Y i)‖ ^ p := by
  rw [mark_eq, norm_prod, Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _)]

theorem integrable_mark_moment (u : E → ℝ) (s p : ℝ) :
    Integrable (fun Y => ‖mark G u r Y‖ ^ p) (scene G r s) := by
  simp only [mark_rpow]
  exact Integrable.fintype_prod (fun i => integrable_moment _ _ _ _ _ _)

theorem mark_moment_le (hu : ∀ e, |u e| ≤ 1) (hp : 0 ≤ p) (hs : 0 ≤ s) :
    (∫ Y, ‖mark G u r Y‖ ^ p ∂scene G r s) ≤ cover p s r := by
  simp only [mark_rpow]
  rw [scene, integral_fintype_prod_eq_prod
    (fun i (Z : ℂ) => ‖q (bias u i) (vertex G r i) (center r i) Z‖ ^ p), ← branchCap_prod]
  exact prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    (fun i _ => moment_branch G r hu hp hs i)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint
end
