module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction.Chain

/-! The two analytic fields may be expanded at moving table origins.
Each coefficient on the restricted series depends on finitely many
table coefficients, with continuous dependence in the table norm. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction

open Filter Finset Meet Selection.Path FormalMultilinearSeries
open scoped Topology

variable {σ E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {l : Filter σ} {m : ℕ}

theorem comp_coeff (q : FormalMultilinearSeries ℝ F G)
    (v : FormalMultilinearSeries ℝ ℝ F) (i : ℕ) :
    (q.comp v).coeff i = ∑ c : Composition i, q c.length (fun j => v.coeff (c.blocksFun j)) := by
  simp only [FormalMultilinearSeries.comp, coeff, sum_apply, compAlongComposition_apply]
  rfl

theorem continuous_comp {q : σ → FormalMultilinearSeries ℝ F G}
    {v : σ → FormalMultilinearSeries ℝ ℝ F} {r : FormalMultilinearSeries ℝ F G}
    {u : FormalMultilinearSeries ℝ ℝ F}
    (hq : ∀ i ≤ m, Tendsto (fun s => q s i) l (𝓝 (r i)))
    (hv : ∀ i ≤ m, Tendsto (fun s => (v s).coeff i) l (𝓝 (u.coeff i))) :
    Tendsto (fun s => ((q s).comp (v s)).coeff m) l (𝓝 ((r.comp u).coeff m)) := by
  simp only [comp_coeff]
  apply tendsto_finsetSum
  intro c _
  apply (hq _ c.length_le).eval
  exact tendsto_pi_nhds.mpr fun j => hv _ (c.blocksFun_le j)

private theorem centered_eq (Y : FormalMultilinearSeries ℝ E F) :
    centered Y = Y.removeZero := by
  funext i
  rcases i with _ | i
  · rfl
  rw [removeZero_of_pos _ (Nat.succ_pos _)]
  exact ite_eq_right (Nat.succ_ne_zero _)

theorem field [CompleteSpace G] {W : F → G} {p : FormalMultilinearSeries ℝ F G}
    {Y : σ → FormalMultilinearSeries ℝ E F} {z : F} {v : σ → FormalMultilinearSeries ℝ ℝ E}
    {c : ℝ → F} {u : ℕ → F} {b : ℕ → G}
    (hW : HasFPowerSeriesAt W p z) (h₀ : Tendsto (fun s => origin (Y s)) l (𝓝 z))
    (hc : AnalyticAt ℝ c 0) (hz : c 0 = z) (hu : Expands c u) (hb : Expands (W ∘ c) b)
    (hY : Agrees l m (pull Y v) u) :
    Tendsto (fun s => pull (fun j => substitute p z (Y j)) v s m) l (𝓝 (b m)) := by
  obtain ⟨q, hq⟩ := hc
  obtain ⟨r, hr⟩ := hW
  have hf : HasFPowerSeriesAt W (p.changeOrigin 0) (c 0) := by
    rw [hz]
    simpa using (hr.changeOrigin (y := 0) (by simpa using hr.r_pos)).hasFPowerSeriesAt
  have he := hb.unique (expands_coeff (hf.comp hq)) .rfl
  have he' := hu.unique (expands_coeff hq) .rfl
  rw [he]
  simp only [pull, substitute, centered_eq, comp_removeZero, FormalMultilinearSeries.comp_assoc]
  apply continuous_comp
  · intro i _
    exact (p.analyticAt_changeOrigin (hr.r_pos.trans_le hr.r_le) i).continuousAt.tendsto.comp
      (tendsto_sub_nhds_zero_iff.mpr h₀)
  rw [he'] at hY
  exact hY

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction
