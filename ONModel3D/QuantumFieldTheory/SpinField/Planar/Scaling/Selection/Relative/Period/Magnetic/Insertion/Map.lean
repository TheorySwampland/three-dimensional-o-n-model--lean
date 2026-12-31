module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Lines
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Transport the admissible insertions and their common local term through a continuous linear measurement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion


open Filter MeasureTheory Finset
open UniqueCFT.Rigidity.Profile (Vector Config place radialCut radialCut_cutoff radialCut_bound exterior)
open QFTInfra.Foundation (radius)
open Current.Multiple (norm_le_radius radius_le_norm)
open scoped Topology Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ε δ : ℝ}

variable {ι W : Type} [Fintype ι] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {x : ι → Vector} {d : ι → ℝ} {F α : Vector → E}

theorem soft_map (L : E →L[ℝ] W) (x : ι → Vector) (t : ℝ) (F : Vector → E) :
    soft x t (L ∘ F) = L ∘ soft x t F := by
  funext z
  rw [Function.comp_apply,soft,soft,map_smul]
  rfl

theorem Admissible.map (h : Admissible x d F α) (L : E →L[ℝ] W) :
    Admissible x d (L ∘ F) (L ∘ α) := by
  refine ⟨h.separate,h.positive,fun i => ?_,?_,fun i => ?_⟩
  · obtain ⟨R,hR,hF⟩ := h.localizes i
    exact ⟨R,hR,L.continuous.comp_continuousOn hF⟩
  · filter_upwards [h.remote] with ε hε
    rw [soft_map]
    exact L.integrable_comp hε
  · obtain ⟨R,hR,hF⟩ := h.principal i
    have he : near x (L ∘ F) i - L ∘ α = L ∘ (near x F i - α) := by
      funext z
      rw [Function.comp_apply,Pi.sub_apply,Pi.sub_apply,map_sub]
      rfl
    exact ⟨R,hR,he.symm ▸ L.integrable_comp hF⟩

theorem Value.congr {f g : ℕ → E} {a : E} (h : Value f a) (he : f =ᶠ[atTop] g) :
    Value g a := by
  have hz : Value (g-f) 0 := by
    refine ⟨[],by simp,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [he] with i hi
    rw [UniqueCFT.Rigidity.Ward.average_nil,Pi.sub_apply,hi,sub_self]
  simpa only [sub_add_cancel,zero_add] using (show Value ((g-f)+f) (0+a) from hz.add h)

variable [CompleteSpace E] [CompleteSpace W]

theorem Admissible.read (h : Admissible x d F α) (L : E →L[ℝ] W) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (∫ z, soft x t (L ∘ F) z) = L (∫ z, soft x t F z) := by
  filter_upwards [h.remote] with t ht
  rw [soft_map]
  exact L.integral_comp_comm ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
