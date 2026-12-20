module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Seam
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! A positive-density interior for translating a fixed finite support
in embedding/polynomial.md, lines 90–96 and continuity/quenched.md,
line 65. The comparison shell has vanishing relative volume. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open Filter StatMech.FrontierA
open scoped Topology
open QuantumFieldTheory.SpinField.Critical.Tail.Layer (radius halfSide)

theorem eventually_interior (S : Finset Site) :
    ∀ᶠ k in atTop, ∀ x ∈ box (2 ^ k), ∀ y ∈ S, x + y ∈ box (chartRadius k + 1) := by
  obtain ⟨m,hm⟩ := (eventually_subset_box S).exists
  filter_upwards [eventually_ge_atTop (m + 1)] with k hk x hx y hy
  have hpow : k < 2 ^ k := Nat.lt_two_pow_self
  have hrad : 2 ^ k + m ≤ chartRadius k + 1 := by
    rw [chartRadius, radius, halfSide, pow_succ]
    omega
  refine (Pressure.box_mem_iff _ _).mpr fun j => ?_
  have hx' := (Pressure.box_mem_iff _ _).mp hx j
  have hy' := (Pressure.box_mem_iff _ _).mp (hm hy) j
  rw [Pi.add_apply]
  omega

theorem eventually_injOn_interior :
    ∀ᶠ k in atTop, Set.InjOn (dyadicProjection k) (box (2 ^ k) : Set Site) := by
  filter_upwards [eventually_injOn_chart, eventually_interior {0}] with k hi hs
  refine hi.mono fun x hx => subset_neighborhood _ ?_
  simpa only [add_zero] using hs x hx 0 (Finset.mem_singleton_self 0)

theorem card_interior (k : ℕ) :
    (Fintype.card (DyadicTorus k) : ℝ) ≤ 8 * ((box (2 ^ k)).card : ℝ) := by
  rw [card_dyadic_torus, isingDyadicSide_eq, Pressure.box_card]
  have h : 2 ^ (k + 2) ≤ 2 * (2 * 2 ^ k + 1 : ℕ) := by rw [pow_add]; omega
  refine (Nat.cast_le (α := ℝ) |>.mpr (Nat.pow_le_pow_left h 3)).trans_eq ?_
  push_cast
  ring

theorem tendsto_shell_density :
    Tendsto (fun k => ((box (chartRadius k + 1) \ box (chartRadius k)).card : ℝ) /
      Fintype.card (DyadicTorus k)) atTop (𝓝 0) := by
  have ht := Periodic.tendsto_inv_side.const_mul 32
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ ht
  filter_upwards [eventually_injOn_chart, eventually_chart_bound] with k hi hb
  have hc := ((box (chartRadius k + 1)).image (dyadicProjection k)).card_le_univ
  rw [Finset.card_image_of_injOn (hi.mono (subset_neighborhood _))] at hc
  have hd : 0 ≤ (Fintype.card (DyadicTorus k) : ℝ) - (box (chartRadius k + 1)).card :=
    sub_nonneg.mpr (Nat.cast_le.mpr hc)
  refine (div_le_div_of_nonneg_right ((le_add_of_nonneg_left hd).trans hb)
    (Nat.cast_nonneg _)).trans_eq ?_
  rw [card_dyadic_torus, Nat.cast_pow]
  have hp : 0 < (isingDyadicSide k : ℝ) := Nat.cast_pos.mpr (isingDyadicSide_pos _)
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
