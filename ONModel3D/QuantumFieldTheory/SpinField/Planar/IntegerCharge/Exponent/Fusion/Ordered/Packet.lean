module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Distance

/-! Distinct nonzero endpoints stay in a fixed annulus on a neighborhood.
Compactness makes the annulus uniform over the set of pairs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered

open Filter QFTInfra.Foundation Estimate
open Quad (d d_cont d_pos)
open scoped Topology

theorem Shape.mono {H H' : ℝ} {P : Pair} (hp : Shape H P) (he : H ≤ H') : Shape H' P := by
  change Shell H 1 P at hp
  refine ⟨hp.base.trans he, hp.pos, hp.sep, ?_⟩
  intro x hx
  obtain ⟨hl,hu⟩ := hp.band x hx
  exact ⟨(one_div_le_one_div_of_le (zero_lt_one.trans_le hp.base) he).trans hl,
    hu.trans (mul_le_mul_of_nonneg_right he zero_le_one)⟩

theorem neighborhood (x : Pair) (hx : x.1 ≠ x.2) (h₁ : x.1 ≠ 0) (h₂ : x.2 ≠ 0) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ᶠ y in 𝓝 x, Shape H y := by
  have band {a : ℝ} (ha : 0 < a) : ∀ᶠ H : ℝ in atTop, 1/H < a ∧ a < H := by
    simp only [one_div]
    exact (tendsto_inv_atTop_zero.eventually_lt_const ha).and (eventually_gt_atTop a)
  obtain ⟨H,hH,⟨hl,hu⟩,hl',hu'⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((band (d_pos h₁.symm)).and (band (d_pos h₂.symm)))).exists
  have hc : Continuous (d 0) := d_cont.comp (continuous_const.prodMk continuous_id)
  have hsep : ∀ᶠ y : Pair in 𝓝 x, y.1 ≠ y.2 :=
    (continuous_fst.continuousAt.ne_iff_eventually_ne continuous_snd.continuousAt).mp hx
  have ha := (hc.comp (continuous_fst : Continuous (Prod.fst : Pair → Point 2))).tendsto x
  have hb := (hc.comp (continuous_snd : Continuous (Prod.snd : Pair → Point 2))).tendsto x
  refine ⟨H,hH,?_⟩
  filter_upwards [hsep,ha.eventually_const_le hl,ha.eventually_le_const hu,
    hb.eventually_const_le hl',hb.eventually_le_const hu'] with y hy h₁l h₁u h₂l h₂u
  refine ⟨hH,zero_lt_one,hy,?_⟩
  intro p hp
  rw [mul_one]
  simp only [ends,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨h₁l,h₁u⟩
  · exact ⟨h₂l,h₂u⟩

theorem together {E : Set Pair} (he : IsCompact E)
    (hi : ∀ x ∈ E, x.1 ≠ x.2 ∧ x.1 ≠ 0 ∧ x.2 ≠ 0) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ᶠ y in 𝓝ˢ E, Shape H y := by
  have ht : ∀ᶠ z in (𝓝ˢ E) ×ˢ (atTop : Filter ℝ), Shape z.2 z.1 := by
    refine he.mem_nhdsSet_prod_of_forall ?_
    intro x hx
    obtain ⟨hs,h₁,h₂⟩ := hi x hx
    obtain ⟨H,_,hH⟩ := neighborhood x hs h₁ h₂
    exact (hH.prod_mk (eventually_ge_atTop H)).mono fun _ hy => hy.1.mono hy.2
  exact ((eventually_ge_atTop (1 : ℝ)).and (tendsto_prod_swap.eventually ht).curry).exists

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered
