module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Layer

/-! Finite spectral sums on a complex radial band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter

open Filter Set
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : H →L[ℂ] H} {d e : ℝ} {x y : H}

def sublevel (K : H →L[ℂ] H) (d : ℝ) : Submodule ℂ H :=
  ⨆ e : Iic d, layer K e

theorem layer_le_sublevel (he : e ≤ d) : layer K e ≤ sublevel K d :=
  le_iSup (fun f : Iic d => layer K f) ⟨e,he⟩

variable [CompleteSpace H]

attribute [local instance] layer_complete

theorem part_inner (hy : y ∈ layer K d) (x : H) :
    ⟪part K d x, y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [part, Submodule.inner_starProjection_left_eq_right]
  exact congrArg (fun z => ⟪x, z⟫_ℂ) (part_self hy)

theorem inner_part (hx : x ∈ layer K d) (y : H) :
    ⟪x, part K d y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [part, ← Submodule.inner_starProjection_left_eq_right]
  exact congrArg (fun z => ⟪z, y⟫_ℂ) (part_self hx)

namespace Levels

variable (hs : Levels K)
include hs

theorem eq_of_part (hp : ∀ d, part K d x = part K d y) : x = y :=
  (hs.expansion x).unique (by simpa only [hp] using hs.expansion y)

theorem mem_layer_of_others (hx : ∀ e, e ≠ d → part K e x = 0) : x ∈ layer K d := by
  have he := (hs.expansion x).unique (hasSum_single d hx)
  exact he.symm ▸ part_mem K d x

theorem sublevel_finite (d : ℝ) : FiniteDimensional ℂ (sublevel K d) := by
  have h (e : ℝ) : FiniteDimensional ℂ (layer K e) := layer_finite hs.compact e
  have hm : sublevel K d ≤ (hs.finite d).toFinset.sup (layer K) := by
    refine iSup_le fun e => ?_
    by_cases h' : layer K e = ⊥
    · rw [h']
      exact bot_le
    exact Finset.le_sup (f := layer K) ((hs.finite d).mem_toFinset.mpr ⟨e.property,h'⟩)
  have : FiniteDimensional ℂ ((hs.finite d).toFinset.sup (layer K) : Submodule ℂ H) :=
    Submodule.finiteDimensional_finset_sup _ _
  exact Submodule.finiteDimensional_of_le hm

theorem sublevel_sum_of_vanish (hx : ∀ e > d, part K e x = 0) :
    x = ∑ e ∈ (hs.finite d).toFinset, part K e x := by
  refine (hs.expansion x).unique (hasSum_sum_of_ne_finset_zero fun e he => ?_)
  by_cases h : e ≤ d
  · by_contra hn
    exact he ((hs.finite d).mem_toFinset.mpr
      ⟨h,(Submodule.ne_bot_iff _).mpr ⟨_,part_mem K e x,hn⟩⟩)
  exact hx e (lt_of_not_ge h)

theorem mem_sublevel : x ∈ sublevel K d ↔ ∀ e > d, part K e x = 0 := by
  constructor
  · intro hx e he
    have hm : sublevel K d ≤ LinearMap.ker (part K e).toLinearMap := by
      refine iSup_le fun f y hy => ?_
      exact part_other hs.symmetric hy (ne_of_gt (lt_of_le_of_lt f.property he))
    exact hm hx
  intro hx
  rw [hs.sublevel_sum_of_vanish hx]
  exact Submodule.sum_mem _ fun e he =>
    layer_le_sublevel ((hs.finite d).mem_toFinset.mp he).1 (part_mem K e x)

theorem sublevel_sum (hx : x ∈ sublevel K d) :
    x = ∑ e ∈ (hs.finite d).toFinset, part K e x :=
  hs.sublevel_sum_of_vanish (hs.mem_sublevel.mp hx)

end Levels

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter
end
