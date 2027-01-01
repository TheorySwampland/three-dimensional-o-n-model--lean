module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor.Bound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Pick one coefficient bound for the shifted Taylor series
and its expansion as a function of the center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor

open Filter
open scoped Topology

open scoped NNReal ENNReal
open Finset Function

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Network Network.Flow
open Start.Local (Coefficients)
open Start.Local.Coefficients (Values)
variable {κ : Type} {F : Frame κ} {M t : ℝ} {s : ℝ≥0}
set_option maxHeartbeats 600000


structure Center (f : ℝ → Values F) (M : ℝ) (s : ℝ≥0) where
  scale : ℝ
  values : ℝ → Coefficients F M
  pieces : ℕ → Coefficients F M
  near : ∀ᶠ t in 𝓝 (0:ℝ), ‖t‖ < (s:ℝ) ∧ ‖scale*t‖ < 1 ∧
    (values t).Taylor f s t ∧
    ∀ j, HasSum (fun k => (scale*t/2)^k • (pieces k).pair j) ((values t).pair j)

theorem center (f : ℝ → Values F) (ha : AnalyticAt ℝ f 0) :
    ∃ M ≥ (1:ℝ), ∃ s > (0:ℝ≥0), Nonempty (Center f M s) := by
  obtain ⟨p,R,h⟩ := ha
  obtain ⟨r,hr,hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h.r_pos
  obtain ⟨s,hs,hs'⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hr'
  have hr₀ : 0 < (r:ℝ) := ENNReal.coe_pos.mp hr
  have hs₀ : 0 < (s:ℝ) := hs
  obtain ⟨C,hC,hb⟩ := Path.shifted_bound (hs'.trans_le h.r_le)
  obtain ⟨D,hD,hd⟩ := block_bound (hs'.trans_le h.r_le)
  let M := max 1 (max (max C D) (s:ℝ)⁻¹)
  have hM : 1 ≤ M := le_max_left _ _
  have hc : C ≤ M := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have he : D ≤ M := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hi : (s:ℝ)⁻¹ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  choose b hbb using fun k => Coefficients.of_series (F := F) (block p r k) hM
    (fun j => geometric hs₀ hD he hi (hd k j))
  choose y hy using fun z : {t : ℝ // ‖t‖ ≤ r} =>
    Coefficients.of_series (F := F) (p.changeOrigin z.val) hM
      (fun j => geometric hs₀ hC hc hi (hb _ z.property j))
  let v (t : ℝ) := if h : ‖t‖ ≤ r then y ⟨t,h⟩ else b 0
  let a := 2/(r:ℝ)
  refine ⟨M,hM,s,hs,⟨⟨a,v,b,?_⟩⟩⟩
  have ht : Tendsto (fun t : ℝ => ‖t‖) (𝓝 0) (𝓝 0) := by simpa using continuous_norm.tendsto (0:ℝ)
  have hu : Tendsto (fun t : ℝ => ‖a*t‖) (𝓝 0) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).const_mul a).norm
  filter_upwards [ht.eventually_le_const hr₀,ht.eventually (gt_mem_nhds hs₀),
    hu.eventually (gt_mem_nhds one_pos)] with t hr hs ha
  have h₃ : (‖t‖₊ : ℝ≥0∞) ≤ r := ENNReal.coe_le_coe.mpr hr
  have h₄ : (s:ℝ≥0∞) < R - ‖t‖₊ := by
    rw [lt_tsub_iff_right,add_comm]
    exact (add_le_add_left h₃ _).trans_lt hs'
  have hh := (h.changeOrigin (h₃.trans_lt hr')).mono (ENNReal.coe_pos.mpr
    (show 0 < s from hs₀)) h₄.le
  rw [zero_add] at hh
  have hv : v t = y ⟨t,hr⟩ := dite_eq_left hr
  refine ⟨hs,ha,?_,fun j => ?_⟩
  · rw [hv]
    exact ⟨_,hh,hy _⟩
  simp only [hv,hbb,hy]
  exact block_sum hr₀ ((h₃.trans_lt hr').trans_le h.r_le) j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor
end
