module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Series
public import Mathlib.Analysis.Analytic.IsolatedZeros


/-! A finite-order zero of the denominator removes the same
number of Taylor terms for every convergent scalar observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial

open Filter Set Finset
open scoped Topology NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → ℝ} {s : ℝ} {D : ℝ → ℝ} {Y : ℝ → E}


theorem peel (k : ℕ) (hY : AnalyticAt ℝ Y 1) :
    ∃ v : E, ∀ (L : E →L[ℝ] ℝ) (g : ℝ → ℝ) (b : ℝ),
      Tendsto g (𝓝[<] 1) (𝓝 b) →
      (∀ᶠ t in 𝓝[<] (1:ℝ), L (Y t) = (t-1)^k * g t) → L v = b := by
  induction k generalizing Y with
  | zero =>
    refine ⟨Y 1,fun L g b hg he => ?_⟩
    simp only [pow_zero,one_mul] at he
    exact tendsto_nhds_unique ((L.continuous.tendsto _).comp
      (hY.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)) (hg.congr' (he.mono fun _ h => h.symm))
  | succ k ih =>
    have hd : AnalyticAt ℝ (fun t => dslope Y 1 t) 1 := by
      obtain ⟨p,hp⟩ := hY
      exact ⟨_,hp.dslope_fslope⟩
    obtain ⟨v,hv⟩ := ih hd
    refine ⟨v,fun L g b hg he => hv L g b hg ?_⟩
    have ht : Tendsto (fun t : ℝ => t-1) (𝓝[<] 1) (𝓝 0) := by
      simpa only [sub_self,id_eq] using
        ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ) ≤ 𝓝 1)).sub_const 1)
    have hc := (ht.pow (k+1)).mul hg
    rw [zero_pow (Nat.succ_ne_zero _),zero_mul] at hc
    have h₀ : L (Y 1) = 0 := tendsto_nhds_unique ((L.continuous.tendsto _).comp
      (hY.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)) (hc.congr' (he.mono fun _ h => h.symm))
    filter_upwards [he,self_mem_nhdsWithin] with t ht h
    have hn : t ≠ 1 := (show t < 1 from h).ne
    rw [dslope_of_ne Y hn,slope_def_module,map_smul,map_sub,h₀,sub_zero,ht,smul_eq_mul,
      pow_succ',mul_assoc,inv_mul_cancel_left₀ (sub_ne_zero.mpr hn)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial
end
