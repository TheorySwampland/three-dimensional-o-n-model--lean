module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Crossing.Strip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Stability of analytic interpolation under exponentially small changes in lattice samples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Crossing

open Set Filter Metric Real
open scoped Topology

variable {ι : Type*} {V : Filter ι} {r : ι → ℝ} {F G : ι → ℂ → ℂ}
    {U D E K : Set ℂ} {c : ℂ} {a b : ℝ}
variable {s u H B : ℝ} {X Y Z : ι → ℕ → ℂ} {S T : ι → ℤ → ℂ}

def Near (V : Filter ι) (r : ι → ℝ) (a : ℝ) (X Y : ι → ℕ → ℂ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in V, ∀ j : ℕ, 0 < j → (j:ℝ) ≤ a*r i →
    ‖X i j - Y i j‖ ≤ exp (-δ*r i)

/-- Uniform interpolation on a small real segment, with the two time orders encoded
by positive and negative indices. Only the required imaginary height is prescribed. -/
def Interpolated (V : Filter ι) (r : ι → ℝ) (s u : ℝ) (S : ι → ℤ → ℂ) : Prop :=
  ∃ (a H : ℝ) (F : ι → ℂ → ℂ), 0 < a ∧ a ≤ s ∧ |u| < H ∧
    (∀ᶠ i in V, DifferentiableOn ℂ (F i) (box (-a) a H)) ∧ Slow V r F (box (-a) a H) ∧
    Near V r a (fun i j => F i (((j:ℝ)*(r i)⁻¹:ℝ):ℂ)) (fun i j => S i j) ∧
    Near V r a (fun i j => F i (-(((j:ℝ)*(r i)⁻¹:ℝ):ℂ))) (fun i j => S i (-(j:ℤ)))

theorem Near.symm (h : Near V r a X Y) : Near V r a Y X := by
  obtain ⟨δ,hδ,he⟩ := h
  exact ⟨δ,hδ,he.mono fun _ hi j hj hja => by rw [norm_sub_rev]; exact hi j hj hja⟩

theorem Near.mono (hr : Tendsto r V atTop) (hab : a ≤ b) (h : Near V r b X Y) :
    Near V r a X Y := by
  obtain ⟨δ,hδ,he⟩ := h
  refine ⟨δ,hδ,?_⟩
  filter_upwards [he,hr.eventually_ge_atTop 0] with i hi hi₀ j hj he
  exact hi j hj (he.trans (mul_le_mul_of_nonneg_right hab hi₀))

theorem Near.trans (hr : Tendsto r V atTop) (h : Near V r a X Y) (k : Near V r a Y Z) :
    Near V r a X Z := by
  obtain ⟨δ,hδ,he⟩ := h
  obtain ⟨γ,hγ,hg⟩ := k
  let b := min δ γ
  have hb : 0 < b := lt_min hδ hγ
  refine ⟨b/2,half_pos hb,?_⟩
  filter_upwards [he,hg,hr.eventually_ge_atTop 0,double_exp hr
    (show -b < -(b/2) from neg_lt_neg (half_lt_self hb))] with i hi hk hr₀ hh j hj hj'
  have h₁ := (hi j hj hj').trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left δ γ)) hr₀))
  have h₂ := (hk j hj hj').trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right δ γ)) hr₀))
  rw [two_mul] at hh
  exact (norm_sub_le_norm_sub_add_norm_sub (X i j) (Y i j) (Z i j)).trans
    ((add_le_add h₁ h₂).trans hh)

theorem Interpolated.replace (hr : Tendsto r V atTop) (h : Interpolated V r s u S)
    (hp : Near V r s (fun i j => S i j) (fun i j => T i j))
    (hm : Near V r s (fun i j => S i (-(j:ℤ))) (fun i j => T i (-(j:ℤ)))) :
    Interpolated V r s u T := by
  obtain ⟨a,H,F,ha,has,hu,hf,hs,h₁,h₂⟩ := h
  exact ⟨a,H,F,ha,has,hu,hf,hs,h₁.trans hr (hp.mono hr has),h₂.trans hr (hm.mono hr has)⟩

theorem Interpolated.reindex {κ : Type*} {W : Filter κ} {τ : κ → ι}
    (ht : Tendsto τ W V) (h : Interpolated V r s u S) :
    Interpolated W (r ∘ τ) s u (S ∘ τ) := by
  obtain ⟨a,H,F,ha,has,hu,hf,hs,⟨δ,hδ,h₁⟩,⟨γ,hγ,h₂⟩⟩ := h
  exact ⟨a,H,F ∘ τ,ha,has,hu,ht.eventually hf,fun ε he => ht.eventually (hs ε he),
    ⟨δ,hδ,ht.eventually h₁⟩,⟨γ,hγ,ht.eventually h₂⟩⟩

theorem Interpolated.passage (hr : Tendsto r V atTop) (h : Interpolated V r s u S)
    (hB : 1 ≤ B) (hF : ∀ i, Differentiable ℂ (F i)) (hG : ∀ i, Differentiable ℂ (G i))
    (hb : ∀ i (z : ℂ), 0 ≤ z.re → z.re ≤ s → ‖F i z‖ ≤ B ∧ ‖G i z‖ ≤ B)
    (hp : Near V r s (fun i j => F i (((j:ℝ)*(r i)⁻¹:ℝ):ℂ)) (fun i j => S i j))
    (hm : Near V r s (fun i j => G i (((j:ℝ)*(r i)⁻¹:ℝ):ℂ)) (fun i j => S i (-(j:ℤ)))) :
    Passage V s u F G := by
  obtain ⟨a,H,K,ha,has,hu,hk,hs,h₁,h₂⟩ := h
  refine passage_of_grid hr ha has hu hB hk hs
    (.of_forall fun i => ⟨(hF i).differentiableOn,fun z hz => (hb i z hz.1 (hz.2.1.trans has)).1⟩)
    (.of_forall fun i => ⟨(hG i).differentiableOn,fun z hz => (hb i z hz.1 (hz.2.1.trans has)).2⟩)
    ?_ ?_
  · exact h₁.trans hr (hp.symm.mono hr has)
  · exact h₂.trans hr (hm.symm.mono hr has)

end Crossing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
