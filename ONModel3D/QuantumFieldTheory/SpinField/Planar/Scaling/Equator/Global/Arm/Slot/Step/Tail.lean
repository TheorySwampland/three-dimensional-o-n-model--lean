module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Area
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The microscopic tail of the tip price

A single-site increment bound suffices for every sufficiently
small tip at fixed radius. The same bound controls dyadic shells
whose tangential widths are below a fixed lattice threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {X H G : Set ℂ}

theorem increment (hb : SiteBound S b) (hx : Sweep.Window X) (hh : Sweep.Window H) :
    |average S (X ∪ H) - average S H| ≤ volume.real X * b := by
  have hb' : 0 ≤ b := (abs_nonneg _).trans (hb 0 ∅)
  have he := average_abs_sub_le hb (hx.union hh) hh
  rw [sdiff_eq_empty.mpr subset_union_right,measureReal_empty,add_zero] at he
  have h : (X ∪ H) \ H ⊆ X := fun _ h => h.1.resolve_right h.2
  exact he.trans (mul_le_mul_of_nonneg_right
    (measureReal_mono h hx.bounded.measure_lt_top.ne) hb')

theorem price_bound (hb : SiteBound S b) (hx : Sweep.Window X) (hh : Sweep.Window H)
    (hg : Sweep.Window G) (ha : volume.real X ≤ 2*l^3*r^2) :
    |price S X H G| ≤ 4*b*l^3*r^2 := by
  have hb' : 0 ≤ b := (abs_nonneg _).trans (hb 0 ∅)
  refine (abs_add_le _ _).trans ?_
  linarith only [increment hb hx hh,increment hb hx hg,mul_le_mul_of_nonneg_left ha hb']

theorem total_bound (hb : SiteBound S b) (hr : 0 < r) (hl : 0 < l) (hu : l ≤ 1) :
    |total S r l| ≤ 8*b*l^3*r^2 := by
  have h (d : Side) : |cost S d r l| ≤ 4*b*l^3*r^2 :=
    price_bound hb (window_tip ..) (window_base ..) (window_outer _) (tip_area d hr hl hu)
  change |cost S .west r l + cost S .east r l| ≤ _
  refine (abs_add_le _ _).trans ?_
  linarith only [h .west,h .east]

theorem pair_bound (hb : SiteBound S b) (hr : 0 < r) (hl : 0 < l) (hu : l ≤ 1) :
    |pair S r l| ≤ 8*b*l^3*r^2 := by
  have h (d : Side) : |layer S d r l| ≤ 4*b*l^3*r^2 :=
    price_bound hb (window_shell ..) (window_base ..)
      ((window_outer _).union (window_tip ..))
      ((measureReal_mono sdiff_subset (window_tip ..).bounded.measure_lt_top.ne).trans
        (tip_area d hr hl hu))
  unfold pair
  refine (abs_add_le _ _).trans ?_
  linarith only [h .west,h .east]

theorem tail (hb : SiteBound S b) (hr : 0 < r) :
    Tendsto (total S r) (𝓝[>] 0) (𝓝 0) := by
  have hh : Tendsto (fun l : ℝ => 8*b*l^3*r^2) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun l : ℝ => l) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (((hi.pow 3).const_mul (8*b)).mul_const (r^2))
  refine squeeze_zero_norm' ?_ hh
  filter_upwards [self_mem_nhdsWithin,
    (show Iio (1:ℝ) ∈ 𝓝[>] 0 from mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos))]
    with l hl hu
  rw [Real.norm_eq_abs]
  exact total_bound hb hr hl (le_of_lt hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step
end
