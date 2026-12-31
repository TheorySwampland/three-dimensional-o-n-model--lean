module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity

/-! A positive lower bound on a varying family of readings is tested
on the compact unit sphere. No choice of converging parameter sequence
or continuity away from the base point is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting

open Filter
open scoped Classical Topology

variable {ι : Type} {l : Filter ι} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem away [FiniteDimensional ℝ F] (g : ι → F → ℝ) (h : ∀ i z, 0 ≤ g i z)
    (hlim : ∀ {T : Type} {u : Filter T} [u.NeBot] (a : T → ι) (v : T → F) (z : F),
      ‖z‖ = 1 → Tendsto a u l → Tendsto v u (𝓝 z) →
        Tendsto (fun i => g (a i) (v i)) u (𝓝 0) → False) :
    ∃ δ > (0:ℝ), ∀ᶠ i in l, ∀ z, ‖z‖ = 1 → δ ≤ g i z := by
  let L := 𝓝[>] (0:ℝ) ×ˢ l
  let good (w : (ℝ × ι) × F) := w.1.1 ≤ g w.1.2 w.2
  have ht : ∀ᶠ w in L ×ˢ 𝓝ˢ (Metric.sphere (0:F) 1), good w := by
    refine (isCompact_sphere (0:F) 1).mem_prod_nhdsSet_of_forall ?_
    intro z hz
    have hz' : ‖z‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
    change ∀ᶠ w in L ×ˢ 𝓝 z, good w
    by_contra hh
    have hm : ∃ᶠ w in L ×ˢ 𝓝 z, ¬good w := by simpa only [not_eventually] using hh
    let U := (L ×ˢ 𝓝 z) ⊓ 𝓟 {w | ¬good w}
    have : U.NeBot := frequently_iff_neBot.mp hm
    have hu : Tendsto Prod.fst U L := tendsto_fst.mono_left inf_le_left
    have hv : Tendsto Prod.snd U (𝓝 z) := tendsto_snd.mono_left inf_le_left
    have hd : Tendsto (fun w : (ℝ × ι) × F => w.1.1) U (𝓝 (0:ℝ)) := hu.fst.mono_right nhdsWithin_le_nhds
    have he : ∀ᶠ w in U, ¬good w :=
      (show ∀ᶠ w in 𝓟 {w | ¬good w}, ¬good w from eventually_principal.mpr
        (fun _ h => h)).filter_mono inf_le_right
    exact hlim _ _ z hz' hu.snd hv
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
        (.of_forall fun w => h _ _) (he.mono fun w hw => (lt_of_not_ge hw).le))
  have hh : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ i in l, ∀ z, ‖z‖ = 1 → δ ≤ g i z := by
    have hs := ht.curry.mono fun _ hx => hx.self_of_nhdsSet
    exact hs.curry.mono fun δ hδ => hδ.mono fun i hi z hz => hi z
      (by simpa only [Metric.mem_sphere,dist_zero_right] using hz)
  exact ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and hh).exists

theorem extend_unit (g : F → ℝ) (h : ∀ z, 0 ≤ g z)
    (hscale : ∀ (a : ℝ) z, g (a • z) = |a| * g z) {δ : ℝ} (hδ : 0 < δ)
    (hu : ∀ z, ‖z‖ = 1 → δ ≤ g z) (z : F) : ‖z‖ ≤ δ⁻¹*g z := by
  by_cases hz : z = 0
  · rw [hz,norm_zero]
    exact mul_nonneg (inv_nonneg.mpr hδ.le) (h _)
  have h₀ := norm_pos_iff.mpr hz
  have ht := hu (‖z‖⁻¹ • z) (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    inv_mul_cancel₀ h₀.ne'])
  rw [hscale,abs_of_pos (by positivity),le_inv_mul_iff₀ h₀] at ht
  rw [le_inv_mul_iff₀ hδ,mul_comm]
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting
end
