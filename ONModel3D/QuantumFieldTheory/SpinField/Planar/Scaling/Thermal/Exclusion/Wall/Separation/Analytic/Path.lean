module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Secant
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A local translation of the marked points has its prescribed
derivative once the coordinate increments on the intervening lattice
paths converge. Different labels can move at different velocities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk

open Filter
open scoped Topology

variable {I ι : Type*} [Fintype I] [DecidableEq I]
    {l : Filter ι} [l.NeBot] {N : ι → ℝ} {X : ι → (I → ℤ) → ℝ}
    {p : ℝ → ι → I → ℤ} {a v w : I → ℝ} {t : ℝ} {G : ℝ → ℝ}

def Edges (l : Filter ι) (N : ι → ℝ) (X : ι → (I → ℤ) → ℝ)
    (p : ℝ → ι → I → ℤ) (t : ℝ) (w : I → ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ u in 𝓝 t, ∀ᶠ j in l,
    ∀ z : I → ℤ, (∀ i, z i ∈ Set.uIcc (p t j i) (p u j i)) →
    ∀ i, |N j * (X j (Function.update z i (z i+1)) - X j z) - w i| ≤ ε

theorem derivative (hn : ∀ᶠ j in l, 0 < N j)
    (hp : ∀ᶠ u in 𝓝 t, ∀ i, Tendsto (fun j => (p u j i:ℝ)/N j)
      l (𝓝 (a i + (u-t)*v i)))
    (hf : ∀ᶠ u in 𝓝 t, Tendsto (fun j => X j (p u j)) l (𝓝 (G u)))
    (h : Edges l N X p t w) :
    HasDerivAt G (∑ i, v i * w i) t := by
  refine hasDerivAt_iff_tendsto_slope.mpr (Metric.tendsto_nhds.mpr fun ε hε => ?_)
  let A := ∑ i, |v i|
  have ha : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let D := ε / (A+1)
  have hd : 0 < D := by unfold D; positivity
  have hu : A*D < ε := (mul_lt_mul_of_pos_right (lt_add_one A) hd).trans_eq
    (mul_div_cancel₀ _ (by positivity))
  have hp₀ : ∀ i, Tendsto (fun j => (p t j i:ℝ)/N j) l (𝓝 (a i)) := by
    simpa only [sub_self,zero_mul,add_zero] using hp.self_of_nhds
  filter_upwards [self_mem_nhdsWithin,hp.filter_mono nhdsWithin_le_nhds,
    hf.filter_mono nhdsWithin_le_nhds,(h D hd).filter_mono nhdsWithin_le_nhds]
    with u hne hp' hf' hh
  have hu' : u-t ≠ 0 := sub_ne_zero.mpr (show u ≠ t from hne)
  have he := secant_limit hn hp₀ hp' hf.self_of_nhds hf' hh
  simp only [add_sub_cancel_left,abs_mul,mul_assoc,← Finset.mul_sum] at he
  rw [Real.dist_eq,slope_def_field]
  have heq : (G u - G t)/(u-t) - ∑ i, v i * w i =
      (G u - G t - (u-t)*(∑ i, v i * w i))/(u-t) := by field_simp
  rw [heq,abs_div,div_lt_iff₀ (abs_pos.mpr hu'),mul_comm ε]
  rw [← Finset.sum_mul] at he
  exact he.trans_lt (mul_lt_mul_of_pos_left hu (abs_pos.mpr hu'))

omit [l.NeBot] in
theorem rounded (hn : Tendsto N l atTop) (a : ℝ) :
    Tendsto (fun i => (⌊a*N i⌋:ℝ) / N i) l (𝓝 a) := by
  have hu : Tendsto (fun i => 1 / N i) l (𝓝 0) := tendsto_const_nhds.div_atTop hn
  have hl := (tendsto_const_nhds (x := a)).sub hu
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hi]
    exact (Int.lt_floor_add_one _).le
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  exact (div_le_iff₀ hi).mpr (Int.floor_le _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk
end
