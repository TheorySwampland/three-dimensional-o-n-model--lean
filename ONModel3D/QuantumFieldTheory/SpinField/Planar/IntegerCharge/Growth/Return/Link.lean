module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length.Result

/-! A fixed inward return compares the two original radii on the
same tail. The bound on their ratio is independent of the return time.
The lattice limit is always taken with this time fixed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return

open Filter NonGaussian History
open Scaling.Collision.Fusion (Slope GoodAt)
open Scaling.FirstZero.Orbit (Cycle)
open Scaling.FirstZero.Return (shift_down)

variable {ν : History.State} {E : Set ℕ} {q : Cycle} {η : ℝ}

theorem Visits.link (hq : Visits E q) (hν : IsFreeBoundaryState betaChi ν)
    (hr : Length.Rich ν η E) :
    ∃ (ρ : Slope) (C : ℝ), 1 ≤ C ∧ ∀ᶠ d in (q.inward.val : Filter ℕ),
      ∀ᶠ n in (q.main.val : Filter ℕ), GoodAt ρ ν C (n-d) n := by
  obtain ⟨C,hC,h⟩ := pair hν hr.positive hr.small
  refine ⟨⟨2-η/2,by linarith only [hr.small],by linarith only [hr.positive]⟩,C,hC,?_⟩
  filter_upwards [hq.inward,(eventually_gt_atTop 0).filter_mono q.inward.property] with d hd hd'
  rw [Cycle.down,shift_down] at hd
  have ht : ∀ᶠ n in (q.main.val : Filter ℕ), n-d ∈ E := Ultrafilter.mem_map.mp hd
  have hu : ∀ᶠ n in (q.main.val : Filter ℕ), n ∈ E := hq.centre
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd'
  filter_upwards [ht,hu,(hr.flat _ (inv_pos.mpr hp)).filter_mono q.main.property,
    (eventually_ge_atTop d).filter_mono q.main.property] with n hi hj hf hn
  refine h (n-d) n (hr.selected _ hi) (hr.selected _ hj) (hr.slow _ hi) (hr.slow _ hj)
    ((hf hj (n-d) (Nat.sub_le ..)).trans ?_)
  rw [Nat.cast_sub hn,sub_sub_cancel,inv_mul_cancel₀ hp.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return
