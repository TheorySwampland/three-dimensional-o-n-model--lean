module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Rate
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Families of sequences with one geometric majorant near a reference point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open Filter
open scoped Topology

variable {I X Y Z : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup Z] {l : Filter I} {r : ℝ}

/-- Individual limits with a geometric bound valid for all indices
on a single neighborhood. -/
structure Varies (l : Filter I) (r : ℝ) (f : I → ℕ → X) (g : ℕ → X) : Prop where
  point : ∀ n, Tendsto (fun i => f i n) l (𝓝 (g n))
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, ∀ n, ‖f i n‖ ≤ C * r^n

namespace Varies

variable {f g : I → ℕ → X} {f₀ g₀ : ℕ → X}

theorem eventually (h : Varies l r f f₀) : ∀ᶠ i in l, Decay r (f i) := by
  obtain ⟨C,hC,he⟩ := h.bound
  exact he.mono fun _ hi => ⟨C,hC,hi⟩

theorem approaches [l.NeBot] (h : Varies l r f f₀) : Approaches l r f f₀ := by
  obtain ⟨C,hC,he⟩ := h.bound
  have h₀ (n) : ‖f₀ n‖ ≤ C * r^n := le_of_tendsto (h.point n).norm (he.mono fun _ hi => hi n)
  refine ⟨h.point,C+C,add_nonneg hC hC,?_⟩
  filter_upwards [he] with i hi n
  exact (norm_sub_le _ _).trans ((add_le_add (hi n) (h₀ n)).trans_eq (add_mul _ _ _).symm)

theorem add (h : Varies l r f f₀) (h' : Varies l r g g₀) :
    Varies l r (fun i n => f i n + g i n) (fun n => f₀ n + g₀ n) := by
  obtain ⟨C,hC,hc⟩ := h.bound
  obtain ⟨D,hD,hd⟩ := h'.bound
  refine ⟨fun n => (h.point n).add (h'.point n),C+D,add_nonneg hC hD,?_⟩
  filter_upwards [hc,hd] with i hi hi' n
  exact (norm_add_le _ _).trans ((add_le_add (hi n) (hi' n)).trans_eq (add_mul _ _ _).symm)

theorem delay (h : Varies l r f f₀) (hr : 0 < r) {x : I → X} {x₀ : X}
    (hx : Tendsto x l (𝓝 x₀)) :
    Varies l r (fun i => Cut.delay (x i) (f i)) (Cut.delay x₀ f₀) := by
  obtain ⟨C,hC,hc⟩ := h.bound
  refine ⟨?_,max (‖x₀‖+1) (C/r),by positivity,?_⟩
  · rintro (_ | n)
    · exact hx
    exact h.point n
  filter_upwards [hc,hx.norm.eventually (gt_mem_nhds (lt_add_one _))] with i hi hi'
  exact delay_bound hr hi'.le hi

end Varies

variable [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z]

theorem tendsto_comp {a : I → Y →L[ℝ] Z} {b : I → X →L[ℝ] Y}
    {a₀ : Y →L[ℝ] Z} {b₀ : X →L[ℝ] Y} (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀)) :
    Tendsto (fun i => (a i).comp (b i)) l (𝓝 (a₀.comp b₀)) :=
  ((show Continuous (fun x : (Y →L[ℝ] Z) × (X →L[ℝ] Y) => x.1.comp x.2)
    from continuous_fst.clm_comp continuous_snd).tendsto _).comp (ha.prodMk_nhds hb)

theorem Varies.pre {f : I → ℕ → Y →L[ℝ] Z} {g : ℕ → Y →L[ℝ] Z}
    {a : I → X →L[ℝ] Y} {a₀ : X →L[ℝ] Y} (h : Varies l r f g) (ha : Tendsto a l (𝓝 a₀)) :
    Varies l r (fun i n => (f i n).comp (a i)) (fun n => (g n).comp a₀) := by
  obtain ⟨C,hC,hc⟩ := h.bound
  refine ⟨fun n => tendsto_comp (h.point n) ha,C*(‖a₀‖+1),by positivity,?_⟩
  filter_upwards [hc,ha.norm.eventually (gt_mem_nhds (lt_add_one _))] with i hi ht n
  exact ((f i n).opNorm_comp_le _).trans ((mul_le_mul (hi n) ht.le (norm_nonneg _)
    ((norm_nonneg _).trans (hi n))).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
