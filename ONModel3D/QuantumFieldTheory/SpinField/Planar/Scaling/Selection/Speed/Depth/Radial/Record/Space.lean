module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Table
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! Exponentially weighted magnetic records in the supremum norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Record

open Filter BoundedContinuousFunction
open scoped Topology

/-- Bounded real sequences, with the supremum norm. -/
abbrev V := ℕ →ᵇ ℝ

/-- The index is the size parameter, and a mask keeps exactly the coordinates below its cutoff. -/
def space : Meet.Weight.Space ℕ V ℝ :=
  Meet.Weight.table ℝ (fun j : ℕ => (j : ℝ)) Nat.cast_nonneg

@[simp] theorem size_eq (j : ℕ) : space.size j = (j : ℝ) := rfl

@[simp] theorem read_apply (j : ℕ) (z : V) : space.read j z = z j := rfl

@[simp] theorem mask_apply (L : ℝ) (z : V) (j : ℕ) :
    (space.mask L z) j = if (j : ℝ) ≤ L then z j else 0 :=
  space.project L j z

theorem entry_bound {B z : ℝ} (hB : 0 ≤ B) (hz : |z| ≤ B) (j : ℕ) :
    ‖Real.exp (-(j : ℝ)) / (1 + B) * z‖ ≤ Real.exp (-(j : ℝ)) := by
  have hD : 0 < 1 + B := add_pos_of_pos_of_nonneg zero_lt_one hB
  have hE := Real.exp_pos (-(j : ℝ))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos hE hD)]
  refine (mul_le_mul_of_nonneg_left hz (div_nonneg hE.le hD.le)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hD]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hE.le

/-- Weight each bounded reading by its coordinate allowance and a common exponential margin. -/
def record (B z : ℕ → ℝ) (hB : ∀ j, 0 ≤ B j) (hz : ∀ j, |z j| ≤ B j) : V :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun j : ℕ => Real.exp (-(j : ℝ)) / (1 + B j) * z j) 1 fun j =>
      (entry_bound (hB j) (hz j) j).trans
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg j)))

@[simp] theorem record_apply (B z : ℕ → ℝ) (hB : ∀ j, 0 ≤ B j) (hz : ∀ j, |z j| ≤ B j)
    (j : ℕ) : record B z hB hz j = Real.exp (-(j : ℝ)) / (1 + B j) * z j := rfl

theorem coordinate_bound (B z : ℕ → ℝ) (hB : ∀ j, 0 ≤ B j) (hz : ∀ j, |z j| ≤ B j)
    (j : ℕ) : ‖record B z hB hz j‖ ≤ Real.exp (-(j : ℝ)) :=
  entry_bound (hB j) (hz j) j

theorem decay {ι : Type*} (l : Filter ι) (B : ℕ → ℝ) {z : ι → ℕ → ℝ}
    (hB : ∀ j, 0 ≤ B j) (hz : ∀ i j, |z i j| ≤ B j) :
    Meet.Weight.Decay l space (fun i => record B (z i) hB (hz i)) := by
  refine ⟨1, zero_lt_one, 1, zero_le_one, .of_forall fun i j => ?_⟩
  simpa only [size_eq, read_apply, neg_one_mul, one_mul] using coordinate_bound B (z i) hB (hz i) j

theorem mask_error (B z : ℕ → ℝ) (hB : ∀ j, 0 ≤ B j) (hz : ∀ j, |z j| ≤ B j) (L : ℝ) :
    ‖space.mask L (record B z hB hz) - record B z hB hz‖ ≤ Real.exp (-L) := by
  have h : ∀ j, ‖space.read j (record B z hB hz)‖ ≤ 1 * Real.exp (-1 * space.size j) := by
    intro j
    simpa only [size_eq, read_apply, neg_one_mul, one_mul] using coordinate_bound B z hB hz j
  simpa only [neg_one_mul, one_mul] using
    Meet.Weight.Space.exterior (X := space) zero_le_one zero_le_one h L

variable {ι : Type*} {l : Filter ι} {z : ι → ℕ → ℝ} {Z : ℕ → ℝ}

/-- A common summable tail turns coordinatewise convergence into norm convergence. -/
theorem tendsto (B : ℕ → ℝ) (hB : ∀ j, 0 ≤ B j) (hz : ∀ i j, |z i j| ≤ B j)
    (hZ : ∀ j, |Z j| ≤ B j) (h : ∀ j, Tendsto (fun i => z i j) l (𝓝 (Z j))) :
    Tendsto (fun i => record B (z i) hB (hz i)) l (𝓝 (record B Z hB hZ)) := by
  let v (i : ι) := record B (z i) hB (hz i)
  let w := record B Z hB hZ
  have hc (j : ℕ) : Tendsto (fun i => ‖v i j - w j‖) l (𝓝 0) := by
    let a := Real.exp (-(j : ℝ)) / (1 + B j)
    simpa only [v, w, a, record_apply, sub_self, norm_zero] using
      (((h j).const_mul a).sub_const (a * Z j)).norm
  refine Metric.tendsto_nhds.mpr fun r hr => ?_
  have htail : Tendsto (fun n : ℕ => 2 * Real.exp (-(n : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul 2
  obtain ⟨N, hN⟩ := (htail.eventually_lt_const (half_pos hr)).exists
  filter_upwards [(eventually_all_finset (Finset.range N)).mpr fun j _ =>
    (hc j).eventually_le_const (half_pos hr)] with i hi
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (space.norming _ _ (half_pos hr).le (fun j => ?_)) (half_lt_self hr)
  rw [map_sub, read_apply, read_apply]
  by_cases hj : j < N
  · exact hi j (Finset.mem_range.mpr hj)
  have hj' : Real.exp (-(j : ℝ)) ≤ Real.exp (-(N : ℝ)) :=
    Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr (le_of_not_gt hj)))
  have hv := coordinate_bound B (z i) hB (hz i) j
  have hw := coordinate_bound B Z hB hZ j
  exact ((norm_sub_le (v i j) (w j)).trans (add_le_add (hv.trans hj') (hw.trans hj'))).trans
    (by linarith only [hN])

/-- Any cutoff tending to infinity gives the same norm limit. -/
theorem tendsto_mask (B : ℕ → ℝ) (hB : ∀ j, 0 ≤ B j) (hz : ∀ i j, |z i j| ≤ B j)
    (hZ : ∀ j, |Z j| ≤ B j) (h : ∀ j, Tendsto (fun i => z i j) l (𝓝 (Z j)))
    {L : ι → ℝ} (hL : Tendsto L l atTop) :
    Tendsto (fun i => space.mask (L i) (record B (z i) hB (hz i))) l (𝓝 (record B Z hB hZ)) := by
  let v (i : ι) := record B (z i) hB (hz i)
  have ht : Tendsto (fun i => ‖space.mask (L i) (v i) - v i‖) l (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun i => mask_error B (z i) hB (hz i) (L i))
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hL)
  have he : Tendsto (fun i => space.mask (L i) (v i) - v i) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr ht
  simpa only [v, sub_add_cancel, zero_add] using he.add (tendsto B hB hz hZ h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Record
end
