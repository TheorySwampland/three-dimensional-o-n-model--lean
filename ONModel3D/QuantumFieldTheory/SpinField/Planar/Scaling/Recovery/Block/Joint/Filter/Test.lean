module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Filter.Record

/-! # Integrals of bounded products on a coupling

Only almost sure bounds are needed for the conditional expectations.
An approximation in two successive limits identifies the weighted
integral of the products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint

open MeasureTheory Filter
open scoped Topology

variable {Ξ : Type*} {A : MeasurableSpace Ξ} [m : MeasurableSpace Ξ] {ρ : Measure Ξ}
    {X Y : Ξ → ℝ}

structure Test (ρ : Measure Ξ) (X : Ξ → ℝ) : Prop where
  measurable : Measurable X
  mem : ∀ᵐ ξ ∂ρ, X ξ ∈ Set.Icc (0:ℝ) 1

namespace Test

theorem of_mem (h : Measurable X) (hx : ∀ ξ, X ξ ∈ Set.Icc (0:ℝ) 1) : Test ρ X :=
  ⟨h,.of_forall hx⟩

theorem prod {I : Type*} [Fintype I] {f : I → Ξ → ℝ}
    (hf : ∀ i, Test ρ (f i)) : Test ρ (fun ξ => ∏ i, f i ξ) := by
  refine ⟨Finset.measurable_fun_prod _ fun i _ => (hf i).measurable,?_⟩
  filter_upwards [ae_all_iff.mpr (fun i => (hf i).mem)] with ξ hξ
  exact ⟨Finset.prod_nonneg fun i _ => (hξ i).1,
    Finset.prod_le_one₀ (fun i _ => (hξ i).1) fun i _ => (hξ i).2⟩

theorem mul (hx : Test ρ X) (hy : Test ρ Y) : Test ρ (fun ξ => X ξ * Y ξ) := by
  refine ⟨hx.measurable.mul hy.measurable,?_⟩
  filter_upwards [hx.mem,hy.mem] with ξ h h'
  exact ⟨mul_nonneg h.1 h'.1,(mul_le_of_le_one_left h'.1 h.2).trans h'.2⟩

variable [IsProbabilityMeasure ρ]

theorem integrable (hx : Test ρ X) : Integrable X ρ :=
  Integrable.of_bound hx.measurable.aestronglyMeasurable 1
    (hx.mem.mono fun _ hi => (Real.norm_of_nonneg hi.1).trans_le hi.2)

theorem conditional (ha : A ≤ m)
    (hx : Measurable X) (hX : ∀ ξ, X ξ ∈ Set.Icc (0:ℝ) 1) :
    Test ρ (ρ[X | A]) :=
  ⟨stronglyMeasurable_condExp.measurable.mono ha le_rfl,conditional_mem hx hX ha⟩

theorem pair {u v : ℕ → Ξ → ℝ} (hu : ∀ n, Test ρ (u n)) (hv : ∀ n, Test ρ (v n))
    (hx : Test ρ X) (hy : Test ρ Y)
    (ha : Tendsto (fun n => ∫ ξ, |u n ξ - X ξ| ∂ρ) atTop (𝓝 0))
    (hb : Tendsto (fun n => ∫ ξ, |v n ξ - Y ξ| ∂ρ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ξ, u n ξ * v n ξ ∂ρ) atTop (𝓝 (∫ ξ, X ξ * Y ξ ∂ρ)) := by
  have ht := ha.add hb
  rw [zero_add] at ht
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) ht
  have hi : Integrable (fun ξ => |u n ξ - X ξ|) ρ :=
    ((hu n).integrable.sub hx.integrable).abs
  have hj : Integrable (fun ξ => |v n ξ - Y ξ|) ρ :=
    ((hv n).integrable.sub hy.integrable).abs
  rw [Real.dist_eq,← integral_sub ((hu n).mul (hv n)).integrable
    (hx.mul hy).integrable,← integral_add hi hj]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) (hi.add hj) ?_)
  filter_upwards [hx.mem,(hv n).mem] with ξ h h'
  refine (abs_sub_le _ (X ξ * v n ξ) _).trans (add_le_add ?_ ?_)
  · rw [← sub_mul,abs_mul,abs_of_nonneg h'.1]
    exact mul_le_of_le_one_right (abs_nonneg _) h'.2
  rw [← mul_sub,abs_mul,abs_of_nonneg h.1]
  exact mul_le_of_le_one_left (abs_nonneg _) h.2

end Test

theorem identify {u : ℕ → ℝ} {v : ℕ → ℕ → ℝ} {w : ℕ → ℝ} {x y : ℝ}
    (hu : Tendsto u atTop (𝓝 x)) (hv : ∀ j, Tendsto (v j) atTop (𝓝 (w j)))
    (hw : Tendsto w atTop (𝓝 y))
    (he : ∀ ε > 0, ∀ᶠ j in atTop, ∀ᶠ n in atTop, |u n - v j n| < ε) :
    x = y := by
  by_contra h
  have hp := abs_pos.mpr (sub_ne_zero.mpr h)
  refine (not_le_of_gt (half_lt_self hp)) ?_
  refine le_of_tendsto ((tendsto_const_nhds.sub hw).abs) ?_
  filter_upwards [he _ (half_pos hp)] with j hj
  exact le_of_tendsto ((hu.sub (hv j)).abs) (hj.mono fun _ hh => hh.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint
end
