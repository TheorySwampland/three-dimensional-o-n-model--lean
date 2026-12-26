module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito.Centering
import ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh.Bridge
import Mathlib.Tactic

/-! Only the two endpoints of the reverse drift survive telescoping.
Their second moments are of order the square of the mesh size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito

open Mesh MeasureTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : Scalar ι} {V : Vector ι}
    {b C s : ℝ} {n k : ℕ}

def endpoint (ι : Type) [Fintype ι] (C s : ℝ) :=
  ((Fintype.card ι : ℝ) * C / s) ^ 2 * (s * moment ι 1)

namespace Control

variable (h : Control b f V C) (hb : 0 < b)
include h hb

theorem radial_le (hs : s ∈ slab b) (x : State ι) :
    |radial V s x| ≤ (Fintype.card ι : ℝ) * C / s * ‖x‖ := by
  have hp := (half_pos hb).trans_le hs.1
  have he (i : ι) : |x i / s * V s x i| ≤ ‖x‖ / s * C := by
    rw [abs_mul, abs_div, abs_of_pos hp]
    exact mul_le_mul (div_le_div_of_nonneg_right (coordinate_le x i) hp.le)
      (h.value s hs x i) (abs_nonneg _) (by positivity)
  exact (abs_sum_bound he).trans_eq (by ring)

theorem boundary_moment (hn : 0 < n) (hk : k ≤ 2*n) (hs : time b n k ∈ slab b) :
    SecondMoment (law (2*n) ι (size b n)) (fun W => boundary V b n W k)
      (endpoint ι C (time b n k) * size b n ^ 2) := by
  have hd := size_pos hb hn
  have ht := (half_pos hb).trans_le hs.1
  let L := size b n * ((Fintype.card ι : ℝ) * C / time b n k)
  have hm : MeasurePreserving (fun W => X W k) (law (2*n) ι (size b n)) (step ι (time b n k)) :=
    ⟨(continuous_X k).measurable, map_X _ _ hd hk⟩
  have hi := integrable_power ι (time b n k) 2
  refine SecondMoment.of_sq_le (h.continuous_boundary hs).measurable
    ((hm.integrable_comp_of_integrable hi).const_mul (L ^ 2)) (fun W => ?_) ?_
  · have he : |boundary V b n W k| ≤ L * ‖X W k‖ := by
      rw [boundary, abs_mul, abs_of_pos hd]
      exact (mul_le_mul_of_nonneg_left (h.radial_le hb hs _) hd.le).trans_eq (by unfold L; ring)
    exact (sq_le_sq' (abs_le.mp he).1 (abs_le.mp he).2).trans_eq (mul_pow _ _ _)
  have hu := integral_power ι ht.le 1
  norm_num at hu
  rw [integral_const_mul, hm.hasLaw.integral_comp hi.aestronglyMeasurable, hu]
  exact le_of_eq (by unfold L endpoint; ring)

theorem boundary_difference (hn : 0 < n) :
    SecondMoment (law (2*n) ι (size b n))
      (fun W => boundary V b n W (2*n) - boundary V b n W n)
      (2 * (endpoint ι C b + endpoint ι C (b / 2)) * size b n ^ 2) := by
  have hl : time b n (2*n) ∈ slab b := by
    rw [time_last b hn]
    exact ⟨by linarith,le_rfl⟩
  have hf : time b n n ∈ slab b := by
    rw [time_first b hn]
    exact ⟨le_rfl,by linarith⟩
  have he := (h.boundary_moment hb hn le_rfl hl).sub
    (h.boundary_moment hb hn (by omega) hf)
  rw [time_last b hn, time_first b hn] at he
  exact he.mono (le_of_eq (by ring))

end Control

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito
end
