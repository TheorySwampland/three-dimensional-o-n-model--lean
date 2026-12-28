module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Reroot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Bound
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-mirror comparison at the actual report mesh

The support radius may be an integer ceiling and the threshold for
the mirror may exceed a fixed multiple of this radius. Both effects
change only constants in the estimate.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh

open Critical Filter MeasureTheory Real
open scoped Topology
open NonGaussian Displacement

private theorem combine {J D C H L M E s r ε q Z : ℝ} (hD : 0 < D)
    (hC : 0 < C) (hH : 0 < H) (hL : 0 ≤ L) (hM : 0 < M) (hE : 0 < E)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hε : 0 < ε) (hu : r ≤ C * (L * M))
    (h : Z ≤ J * (H * L⁻¹ ^ 3 * E) +
      D * (H * L⁻¹ ^ 3 * M ^ q) * (r / s) ^ (3 + ε)) :
    Z ≤ max J (D * C ^ (3 + ε)) * H * L⁻¹ ^ 3 *
      (E + M ^ q * (L * M / s) ^ (3 + ε)) := by
  refine h.trans ?_
  rw [mul_add]
  apply add_le_add
  · rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hH.le) (by positivity)) hE.le
  · have hratio := Real.rpow_le_rpow (div_nonneg hr hs) (div_le_div_of_nonneg_right hu hs)
      (by positivity : 0 ≤ 3 + ε)
    rw [mul_div_assoc, Real.mul_rpow hC.le (by positivity)] at hratio
    refine (mul_le_mul_of_nonneg_left hratio (by positivity)).trans ?_
    have hl : D * C ^ (3 + ε) ≤ max J (D * C ^ (3 + ε)) := le_max_right _ _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hl hH.le) (by positivity)) (by positivity))
    exact le_of_eq (by ring)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Network}
    {h : ℕ → ℝ} {A C ε γ c H q : ℝ}

theorem IncrementBound.mirror (hi : IncrementBound ν U h A C ε γ c H q)
    {a δ : ℝ} (hh : ReportScaleBound h a δ)
    (ht : Tendsto (fun n : ℕ => n * h n) atTop atTop)
    (hA : 0 ≤ A) (hC : 0 < C) (hε : 0 < ε) (hH : 0 < H)
    (hν : IsFreeBoundaryState betaChi ν) (hb : Current.BoundedTwist) :
    ∃ K : ℝ, 0 < K ∧ MirrorBound ν U h A C ε γ c K q := by
  obtain ⟨k, hk, hd⟩ := hi
  obtain ⟨J, hJ, hj⟩ := Shell.mirror_bound_of_twist hν hb
  have hD := shiftCost_pos cost_pos ε
  refine ⟨max J (shiftCost cost ε * (4 * C) ^ (3 + ε)) * H,
    by positivity, 18 + 4 * k, by omega, ?_⟩
  have hr := (hh.tendsto_radius hC hA ht).eventually_gt_atTop 0
  filter_upwards [hd, eventually_forall_ge_atTop.mpr (hr.and
    ((hh.radius_upper hC hA ht 2).and (hh.positive.and (hh.tendsto_log.eventually_ge_atTop 0))))]
    with n hn hgood m hm hm' p s hs hs'
  obtain ⟨E, W, he, hw⟩ := hn m hm hm' p
  obtain ⟨hr', hupper, hp, hlog⟩ := hgood m hm
  change 0 ≤ Real.log (1 / h m) at hlog
  have hM : 0 < depth A (h m) := Real.rpow_pos_of_pos (by positivity) _
  have hL : 0 ≤ length h m := mul_nonneg (Nat.cast_nonneg _) hp.le
  have hu : ((2 * reportRadius h C A m : ℕ) : ℝ) ≤ 4 * C * (length h m * depth A (h m)) := by
    refine hupper.trans_eq ?_
    unfold length depth
    push_cast
    ring
  rw [Nat.add_mul, Nat.mul_assoc 4] at hs
  have hk' : k * (2 * reportRadius h C A m) ≤ s / 2 := by
    rw [mul_left_comm k 2]
    omega
  have hmirror := he.mirror hw (by positivity) hε hν hJ hj (by omega) (by omega : _ < s) hk'
  exact combine hD (by positivity) hH hL hM (exp_pos _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hε hu hmirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh
end
