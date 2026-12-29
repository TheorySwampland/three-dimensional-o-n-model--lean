module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Drift

/-! # Removing the heat endpoint displacement after the lattice limit -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open Filter Complex Metric Set
open scoped Topology

open Ultra
open scoped InnerProductSpace

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  [∀ i, FiniteDimensional ℂ (E i)]
  (A : ∀ i, E i →L[ℂ] E i) (hp : ∀ i, (A i).IsPositive) (hn : ∀ i, ‖A i‖ ≤ 1)
  {r : ι → ℝ} {V : Ultrafilter ι} (hr' : Tendsto r V atTop)
  {s : ℝ} (hs : 0 < s) (X Y : operators E) (u v : sections E) (odd : Bool)

include hp hn hr' hs in
theorem centered_zero {F : ℝ → ℂ}
    (hdisp : ∀ᶠ κ : ℝ in 𝓝[>] 0, Tendsto (fun i =>
      ⟪u.val i,displaced (A i) (X.val i) (Y.val i) odd (order κ (r i))
        (Energy.ticks (r i) s) (v.val i)⟫_ℂ) V (𝓝 0))
    (hcent : ∀ κ : ℝ, Tendsto (fun i =>
      ⟪u.val i,centered (A i) (X.val i) (Y.val i) odd (order κ (r i))
        (Energy.ticks (r i) s) (v.val i)⟫_ℂ) V (𝓝 (F κ))) :
    Tendsto F (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,hC⟩ := row_bound A hp hn X Y u v odd
  have hid : Tendsto (fun κ : ℝ => κ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hm : Tendsto (fun κ : ℝ => C * (2*slope*(κ/s))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_div,mul_zero] using ((hid.div_const s).const_mul (2*slope)).const_mul C
  have hk : ∀ᶠ κ : ℝ in 𝓝[>] 0, 1400*κ < s :=
    (hid.const_mul 1400).eventually (gt_mem_nhds (by simpa using hs))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hm
  filter_upwards [hdisp,hk,self_mem_nhdsWithin] with κ hκ hsmall hpos
  have hl := (hκ.sub (hcent κ)).norm
  rw [zero_sub,norm_neg] at hl
  refine le_of_tendsto_of_tendsto hl (((allowance_limit hpos hs).comp hr').const_mul C) ?_
  filter_upwards [hr'.eventually (order_short hpos hsmall)] with i hi
  exact hC i _ _ hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
