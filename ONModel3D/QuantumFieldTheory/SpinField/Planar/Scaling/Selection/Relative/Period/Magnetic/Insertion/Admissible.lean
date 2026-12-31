module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Hole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Lines
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A family of insertions has one common principal part at each leg. Subtracting a calibrated pair removes it for all relative hole sizes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion


open Filter MeasureTheory Finset
open UniqueCFT.Rigidity.Profile (Vector Config place radialCut radialCut_cutoff radialCut_bound exterior)
open QFTInfra.Foundation (radius)
open Current.Multiple (norm_le_radius radius_le_norm)
open scoped Topology Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ε δ : ℝ}

variable {ι : Type} [Fintype ι] {x : ι → Vector} {d : ι → ℝ}
    {F α : Vector → E}

structure Admissible (x : ι → Vector) (d : ι → ℝ) (F α : Vector → E) : Prop where
  separate : Function.Injective x
  positive : ∀ i, 0 < d i
  localizes : ∀ i, ∃ R > 0, ContinuousOn (near x F i) (puncture R)
  remote : ∀ᶠ t in 𝓝[>] (0:ℝ), Integrable (soft x t F)
  principal : ∀ i, ∃ R > 0, IntegrableOn (near x F i - α) (puncture R)

theorem Admissible.split {a : ℝ → ℝ} (h : Admissible x d F α) (ha : Shrinks a) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Integrable (hard x d t F) ∧
      (∫ z, hard x d t F z) = (∫ z, soft x (a t) F z) +
        ∑ i, difference (a t) (t*d i) (near x F i) :=
  split_integral ha h.separate h.positive h.localizes h.remote

variable {y : Fin 2 → Vector} {i : ι} {G β : Vector → E} (L : E →L[ℝ] E)

omit [Fintype ι] in
theorem paired {R : ℝ} (hf : IntegrableOn (near x F i - α) (puncture R))
    (hg : ∀ j, IntegrableOn (near y G j - β) (puncture R))
    (hl : ∀ z, L (β z + β z) = α z) :
    IntegrableOn (fun z => near x F i z - L (near y G 0 z + near y G 1 z)) (puncture R) := by
  have he : (fun z => near x F i z - L (near y G 0 z + near y G 1 z)) =
      (near x F i - α) - fun z => L (((near y G 0 - β) + (near y G 1 - β)) z) := by
    funext z
    simp only [Pi.sub_apply,Pi.add_apply]
    rw [sub_add_sub_comm,map_sub,hl]
    abel
  rw [he]
  exact hf.sub (L.integrable_comp ((hg 0).add (hg 1)))

variable [CompleteSpace E] {a : ℝ → ℝ}

theorem compare_leg (ha : Shrinks a) (hf : Admissible x d F α)
    (hg : Admissible y (fun _ => d i) G β) (hl : ∀ z, L (β z + β z) = α z) :
    Tendsto (fun t => difference (a t) (t*d i) (near x F i) -
      L (∑ j, difference (a t) (t*d i) (near y G j))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨r,hr,hf₀⟩ := hf.principal i
  obtain ⟨s,hs,hg₀⟩ := hg.principal 0
  obtain ⟨u,hu,hg₁⟩ := hg.principal 1
  let R := min r (min s u)
  have hv : 0 < R := lt_min hr (lt_min hs hu)
  have ht := Shrinks.radius (hf.positive i)
  have hi := paired L (hf₀.mono_set (puncture_subset (show R ≤ r from min_le_left _ _)))
    (β := β) (y := y) (G := G) (fun j => by
      fin_cases j
      · exact hg₀.mono_set (puncture_subset ((min_le_right _ _).trans (min_le_left _ _)))
      exact hg₁.mono_set (puncture_subset ((min_le_right _ _).trans (min_le_right _ _)))) hl
  refine (difference_local ha ht hv hi).congr' ?_
  filter_upwards [adjust_eventually ha ht (hf.localizes i),
    adjust_eventually ha ht (hg.localizes 0),adjust_eventually ha ht (hg.localizes 1)]
    with t hf' h₀ h₁
  change Integrable (adjust (a t) (t*d i) (near y G 0)) at h₀
  change Integrable (adjust (a t) (t*d i) (near y G 1)) at h₁
  simp only [difference,Fin.sum_univ_two]
  have hG : Integrable (fun z => adjust (a t) (t*d i) (near y G 0) z +
      adjust (a t) (t*d i) (near y G 1) z) := h₀.add h₁
  rw [← integral_add h₀ h₁,← L.integral_comp_comm hG,
    ← integral_sub hf' (L.integrable_comp hG)]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    simp only [adjust,smul_sub,smul_add,map_smul,map_add])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
