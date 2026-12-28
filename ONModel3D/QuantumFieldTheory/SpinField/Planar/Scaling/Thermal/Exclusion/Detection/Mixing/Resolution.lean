module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Component
import Mathlib.Tactic.Abel

/-! Selecting one charge before the radial expansion is unnecessary.
If the initial state is in that charge, uniqueness of the expansion
and commutation of the heat step force each spectral mode into it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open Filter Selection.Threshold
open scoped Topology InnerProductSpace

structure Resolution (P : Fiber) where
  mode : ℝ → P.E
  eigen : ∀ e, mode e ∈ level P.heat e
  state : ℕ → P.E
  expansion : ∀ k, HasSum (fun e => multiplier k e • mode e) (state k)

variable {P : Fiber} {χ : P.Charge} {x y : P.E}

private theorem zero_mode (v : ℝ → P.E) (hv : ∀ e, v e ∈ level P.heat e)
    (h : Tendsto (fun S : Finset ℝ => ∑ e ∈ S, v e) atTop (𝓝 0)) (e : ℝ) : v e = 0 := by
  have hi : Tendsto (fun S : Finset ℝ => ⟪∑ a ∈ S, v a,v e⟫_ℝ)
      atTop (𝓝 0) := by
    simpa only [inner_zero_left] using h.inner (𝕜 := ℝ) (tendsto_const_nhds (x := v e))
  have he : ⟪v e,v e⟫_ℝ = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hi ?_
    filter_upwards [eventually_ge_atTop ({e} : Finset ℝ)] with S hS
    rw [sum_inner,Finset.sum_eq_single_of_mem e (hS (Finset.mem_singleton_self _))]
    exact fun j _ hj => distinct (hv j) (hv e) hj
  exact inner_self_eq_zero.mp he

theorem Resolution.own (v : Resolution P) (h : P.project χ (v.state 0) = v.state 0)
    (e : ℝ) : P.project χ (v.mode e) = v.mode e := by
  have hi : Tendsto (fun S : Finset ℝ => ∑ a ∈ S, v.mode a) atTop (𝓝 (v.state 0)) := by
    have h' : HasSum v.mode (v.state 0) := by
      simpa only [multiplier,pow_zero,Real.one_rpow,one_smul] using v.expansion 0
    exact h'
  let w (e : ℝ) := P.project χ (v.mode e) - v.mode e
  have hw (e) : w e ∈ level P.heat e := by
    refine (level P.heat _).sub_mem (Module.End.mem_eigenspace_iff.mpr ?_) (v.eigen e)
    have he : P.heat (v.mode e) = Real.exp (-e) • v.mode e :=
      Module.End.mem_eigenspace_iff.mp (v.eigen e)
    change P.heat (P.project χ _) = _
    rw [P.commute,he,map_smul]
  refine sub_eq_zero.mp (zero_mode w hw ?_ e)
  have ht := (((P.project χ).continuous.tendsto _).comp hi).sub hi
  simpa only [w,Finset.sum_sub_distrib,Function.comp_apply,map_sum,h,sub_self] using ht

def Resolution.component (v : Resolution P) (h : P.project χ (v.state 0) = v.state 0) :
    Component P χ := ⟨v.mode,v.eigen,v.own h,v.state,v.expansion⟩

/-- In the real reflection space a charge is restriction to a
measurable part. In particular its complement preserves the cone. -/
structure Order (P : Fiber) (χ : P.Charge) : Prop where
  dual : ∀ v, v ∈ P.positive ↔ ∀ z ∈ P.positive, 0 ≤ ⟪v,z⟫_ℝ
  complement : ∀ v ∈ P.positive, v - P.project χ v ∈ P.positive

theorem Order.portion (h : Order P χ) (hx : x ∈ P.positive) (hy : y - x ∈ P.positive)
    (hf : P.project χ y = y) : P.project χ x = x := by
  have hp := h.complement _ hx
  have hn := h.complement _ hy
  rw [map_sub,hf,show y-x-(y-P.project χ x) = -(x-P.project χ x) by abel] at hn
  have ho := (h.dual _).mp hn _ hp
  rw [inner_neg_left,neg_nonneg] at ho
  exact (sub_eq_zero.mp (real_inner_self_nonpos.mp ho)).symm

theorem Order.reflect (h : Order P χ) {T : P.E →L[ℝ] P.E}
    (hi : Function.Injective T) (ht : ∀ v, T (P.project χ v) = P.project χ (T v))
    (hx : T x ∈ P.positive) (hy : T y - T x ∈ P.positive)
    (hf : P.project χ y = y) : P.project χ x = x := by
  apply hi
  rw [ht]
  exact h.portion hx hy (by rw [← ht,hf])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
