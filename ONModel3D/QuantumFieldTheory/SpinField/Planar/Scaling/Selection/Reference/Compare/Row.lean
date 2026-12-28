module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Trichotomy
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-! Pair two actual visits instead of postulating an infinite reference solution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare

open Filter Real Meet.Green Meet.Trajectory
open scoped Topology

variable {ι H G X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {γ C K : ℝ} {l : Filter ι} {z z' : ι → ℤ → H}
    {A : ℤ → H × H × H →L[ℝ] G} {P : H →L[ℝ] X}

variable {L R : H →L[ℝ] G} {ρ : ℝ} {U V : ι → ℤ → H →L[ℝ] G}

omit [NormedSpace ℝ H] in
theorem mild_difference (h : Mild l z) : Mild (l ×ˢ l) (fun p i => z p.1 i - z p.2 i) := by
  intro δ hδ
  obtain ⟨B,hB,hb⟩ := h δ hδ
  refine ⟨B+B,add_nonneg hB hB,?_⟩
  filter_upwards [hb.prod_mk hb] with p hp i
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hp.1 i) (hp.2 i))

theorem two_sided [CompleteSpace H] [l.NeBot] (M : Mode L R P ρ K)
    (hρ : 0 < ρ) (hK : 0 ≤ K) (hz : Mild l z)
    (hc : ∃ x, Tendsto (fun s => P (z s 0)) l (𝓝 x))
    (he : ∀ i, ∃ y, Tendsto (fun s => R (z s (i+1)) - L (z s i)) l (𝓝 y))
    (j : ℤ) : ∃ x, Tendsto (fun s => z s j) l (𝓝 x) := by
  apply CompleteSpace.complete
  rw [IsUniformAddGroup.cauchy_map_iff_tendsto]
  have h₀ := half_pos hρ
  have hm := (M.response hK).kernel.inverse h₀ (half_lt_self hρ) (hK.trans (modeCost_ge _ hK))
  refine ⟨inferInstance,pin hm h₀ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (equation_bound L R) (mild_difference hz) ?_ ?_ j⟩
  · obtain ⟨_,ht⟩ := hc
    have hf : Tendsto Prod.fst (l ×ˢ l) l := tendsto_fst
    have hs : Tendsto Prod.snd (l ×ˢ l) l := tendsto_snd
    simpa only [Function.comp_apply,map_sub,sub_self] using! (ht.comp hf).sub (ht.comp hs)
  intro i
  obtain ⟨_,ht⟩ := he i
  have hf : Tendsto Prod.fst (l ×ˢ l) l := tendsto_fst
  have hs : Tendsto Prod.snd (l ×ˢ l) l := tendsto_snd
  have hu := (ht.comp hf).sub (ht.comp hs)
  rw [sub_self] at hu
  refine hu.congr fun p => ?_
  rw [equation_apply,map_sub,map_sub,Function.comp_apply,Function.comp_apply]
  exact sub_sub_sub_comm _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare
end
