module

public import Mathlib.Topology.UrysohnsLemma

/-! A cutoff away from zero can absorb the first power in the point mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count

open Set

variable {a b δ : ℝ} {f g : ℝ → ℝ}

structure Cutoff (a b u v : ℝ) (f : ℝ → ℝ) : Prop where
  continuous : Continuous f
  range : ∀ x, x * f x ∈ Icc (0 : ℝ) 1
  zero : ∀ x, x ∉ Ioo a b → x * f x = 0
  one : ∀ x ∈ Icc u v, x * f x = 1

theorem cutoff {u v : ℝ} (ha : 0 < a) (hu : a < u) (hv : v < b) :
    ∃ f, Cutoff a b u v f := by
  have hd : Disjoint (Ioo a b)ᶜ (Icc u v) :=
    disjoint_left.mpr fun _ hx hy => hx (Icc_subset_Ioo hu hv hy)
  obtain ⟨g,h₀,h₁,hg⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_Ioo.isClosed_compl isClosed_Icc hd
  let f (x : ℝ) := g x / max x a
  have he (x : ℝ) : x * f x = g x := by
    unfold f
    by_cases hx : x ∈ Ioo a b
    · rw [max_eq_left hx.1.le, mul_div_cancel₀ _ (ha.trans hx.1).ne']
    have h : g x = 0 := h₀ hx
    rw [h, zero_div, mul_zero]
  refine ⟨f, ?_, fun x => by rw [he]; exact hg x, fun x hx => (he x).trans (h₀ hx),
    fun x hx => (he x).trans (h₁ hx)⟩
  exact g.continuous.div (continuous_id.max continuous_const)
    (fun x => (ha.trans_le (le_max_right x a)).ne')

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count
end
