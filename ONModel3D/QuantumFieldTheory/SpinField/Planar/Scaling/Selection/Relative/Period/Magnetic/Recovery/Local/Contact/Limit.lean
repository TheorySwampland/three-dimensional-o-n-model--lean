module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Contact.Reference
import Mathlib.Tactic.FinCases

/-! One physical magnetic leg has a convergent local response after subtracting the full calibrated pair. Its fixed outer sphere can be changed without altering convergence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Contact

open Filter MeasureTheory Set
open UniqueCFT.Rigidity.Profile (Vector)
open QFTInfra.Foundation (radius)
open Current.Multiple (norm_le_radius radius_le_norm)
open Insertion
open scoped Topology Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r s t ε : ℝ} {f g : Vector → E}


variable {ι : Type} [Fintype ι] {x : ι → Vector} {d : ι → ℝ} {α β : Vector → E}
    {y : Fin 2 → Vector} {i : ι} (L : E →L[ℝ] E)

omit [Fintype ι] in
theorem subtract_cut [CompleteSpace E] {d : ℝ} (hf : Integrable (cut r (t*d) f))
    (hg : ∀ j, Integrable (cut r (t*d) (near y g j))) :
    (∫ z, cut r (t*d) f z) - L (∑ j, ∫ z, cut r (t*d) (near y g j) z) =
      ∫ z, cut r (t*d) (fun z => f z - L (near y g 0 z + near y g 1 z)) z := by
  have hh : Integrable (fun z => cut r (t*d) (near y g 0) z + cut r (t*d) (near y g 1) z) :=
    (hg 0).add (hg 1)
  rw [Fin.sum_univ_two,← integral_add (hg 0) (hg 1),← L.integral_comp_comm hh,
    ← integral_sub hf (L.integrable_comp hh)]
  exact integral_congr_ae (.of_forall fun z => by
    simp only [cut,smul_sub,smul_add,map_smul,map_add])

variable [CompleteSpace E]

theorem contact (hf : Admissible x d f α) (hg : Admissible y (fun _ => d i) g β)
    (hl : ∀ z, L (β z + β z) = α z) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ v, Tendsto (fun t =>
      (∫ z, cut r (t*d i) (near x f i) z) - L (∫ z, hard y (fun _ => d i) t g z))
        (𝓝[>] 0) (𝓝 v) := by
  obtain ⟨s,hs,hs₀⟩ := hf.principal i
  obtain ⟨u,hu,hu₀⟩ := hg.principal 0
  obtain ⟨v,hv,hv₀⟩ := hg.principal 1
  let R := min s (min u v)
  have hR : 0 < R := lt_min hs (lt_min hu hv)
  have hG := paired L (hs₀.mono_set (puncture_subset (show R ≤ s from min_le_left _ _)))
    (β := β) (y := y) (G := g) (fun j => by
      fin_cases j
      · exact hu₀.mono_set (puncture_subset ((min_le_right _ _).trans (min_le_left _ _)))
      exact hv₀.mono_set (puncture_subset ((min_le_right _ _).trans (min_le_right _ _)))) hl
  filter_upwards [self_mem_nhdsWithin,small_cut hf i,outside_eventually hg,
    (nhdsWithin_le_nhds (gt_mem_nhds hR) : ∀ᶠ r in 𝓝[>] (0:ℝ), r < R)] with r hr h₁ h₂ hr'
  refine ⟨_,((cut_limit (Shrinks.radius (hf.positive i)) hr hr' hG).sub_const
    (L (∫ z, outsideCut y r g z))).congr' ?_⟩
  filter_upwards [h₁,h₂] with t h₃ h₄
  rw [h₄.2.2,map_add,← subtract_cut L h₃ h₄.2.1,sub_sub,add_comm]

omit [CompleteSpace E] in
theorem enlarge {p : ℝ → E} (hr : 0 < r)
    (hf : ∀ᶠ a in 𝓝[>] (0:ℝ), Integrable (cut r (a*t) f))
    (hp : ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ v, Tendsto (fun a =>
      (∫ z, cut s (a*t) f z) - p a) (𝓝[>] 0) (𝓝 v))
    (hs : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ a in 𝓝[>] (0:ℝ), Integrable (cut s (a*t) f)) :
    ∃ v, Tendsto (fun a => (∫ z, cut r (a*t) f z) - p a) (𝓝[>] 0) (𝓝 v) := by
  obtain ⟨s,⟨v,hv⟩,hi,_⟩ := (hp.and (hs.and
    (nhdsWithin_le_nhds (gt_mem_nhds hr) : ∀ᶠ s in 𝓝[>] (0:ℝ), s < r))).exists
  have hg : Integrable (cut r s f) := by
    obtain ⟨a,ha,hb⟩ := (hf.and hi).exists
    rw [cut_split r s (a*t)] at ha
    exact (integrable_add_iff_integrable_left hb).mp ha
  refine ⟨_,(hv.const_add (∫ z, cut r s f z)).congr' ?_⟩
  filter_upwards [hi] with a ha
  rw [cut_split r s (a*t)]
  simp only [Pi.add_apply,integral_add hg ha,add_sub_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Contact
end
