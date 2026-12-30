module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment.Sparse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment.Power

/-! Wall bounds for a sum and for the two pieces of the clipped input. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction Detect
open Detect (gibbsAverage freeCube prediction)
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd (sparse sparse_apply count count_pos count_one
  count_eq reach cell cell_inside cell_separated)
open Stress.Fixed.Construction.Displacement.Posterior (Local)
open Detect.Displacement.Posterior (normMoment normMoment_nonneg Costs)
open QFTInfra.LatticeMaximalCorrelation (shift shift_shift shift_zero shift_sub)

variable {β C A H δ : ℝ} {d r R k m b F : ℕ} {X Y : Observable}

/-- Transfer the raw moment to a larger free volume. -/
theorem outer_moment [Coupling β] (h : Costs β b C A) (hr : b ≤ r) (hR : 2*r ≤ R)
    (hX : Continuous X) (hd : DependsOn X (box r : Set Site)) {p : ℕ} (hp : 0 < p) :
    high β p X R ^ p ≤ C * normMoment β r p X := by
  have h₀ := h.lower.trans hr
  have hh := h.moment hr hR (Stress.Fixed.Construction.Displacement.origin_mem R)
    ⟨.of_continuous hX,hd⟩ p
  rw [shift_zero] at hh
  exact (high_wall hp (by omega) hX).trans hh

theorem high_split (β : ℝ) (k R : ℕ) (hX : Continuous X) (hY : Continuous Y) :
    high β (k+1) X R ^ (k+1) ≤ 2^(k+1) *
      (high β (k+1) (X-Y) R ^ (k+1) + high β (k+1) Y R ^ (k+1)) := by
  simp only [high_pow β (Nat.succ_pos k)]
  refine two_moment β R _ (continuous_update _ (hX.sub hY))
    (continuous_update _ hY) (continuous_update _ hX) (fun σ => ?_)
  rw [wall_sub β R hX hY,Pi.sub_apply]
  simpa only [sub_add_cancel] using abs_add_le
    (gibbsAverage β (box (R-1)) X σ - gibbsAverage β (box (R-1)) Y σ)
    (gibbsAverage β (box (R-1)) Y σ)

theorem low_bound [Coupling β] (h : Costs β b C A) (hr : b ≤ r) (hR : 2*r ≤ R)
    (hX : Continuous X) (hd : DependsOn X (box r : Set Site))
    (hH : 0 < H) (hu : (count d)^(3*k) * normMoment β r 1 X ≤ H)
    (hδ : 1 ≤ δ * (count d)^k) :
    high β (k+1) (low ((count d)^2*H) X) R ^ (k+1) ≤ C*δ*H^(k+1) := by
  have hn := count_pos d
  have hT : 0 < (count d)^2*H := by positivity
  refine (outer_moment h hr hR (low_continuous _ hX) (low_depends _ hd) (Nat.succ_pos k)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((low_moment _ _ _ hT.le hX).trans ?_) h.pos.le
  have h₁ := mul_le_mul_of_nonneg_left hu (pow_nonneg hH.le k)
  apply le_of_mul_le_mul_right _ (pow_pos hn k)
  calc
    _ = H^k * (count d ^ (3*k) * normMoment β r 1 X) := by
      rw [mul_pow,pow_mul' (count d) 3,← pow_mul (count d) 2,pow_mul' (count d) 2]
      ring
    _ ≤ H^(k+1) := h₁.trans_eq (pow_succ H k).symm
    _ ≤ _ := by
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right hδ (pow_nonneg hH.le (k+1))).trans_eq
          (show δ*count d^k*H^(k+1) = δ*H^(k+1)*count d^k by ring)

theorem rest_bound [Coupling β] (h : Costs β b C A) (hr : b ≤ r) (hR : 2*r ≤ R)
    (hX : Continuous X) (hd : DependsOn X (box r : Set Site))
    (hm : m * reach d r + reach d r ≤ R) (hH : 0 < H)
    (hx : normMoment β r (k+1) X ≤ H^(k+1)) (hδ : 1 ≤ δ * (count d)^k) :
    let Y := tail ((count d)^2*H) X
    high β (k+1) (Y - diff d r m Y) R ^ (k+1) ≤
      loss (k+1) m * (C+C^2) * δ * H^(k+1) := by
  intro Y
  have hy : Continuous Y := tail_continuous _ hX
  have ht : (0 + m * reach d r) + reach d r ≤ R := by omega
  have hc := h.pos
  have hn := count_pos d
  have hu := complement_bound (d := d) (r := r) (β := β) (s := R) (p := k+1)
    (t := 0) hy m (by positivity : 0 ≤ (C+C^2)/count d^k * H^(k+1))
    (sparse_bound h hr hR hX hd hH hx ht) 0
    (Stress.Fixed.Construction.Displacement.origin_mem _)
  rw [shift_zero] at hu
  have h₀ := h.lower.trans hr
  refine (high_wall (β := β) (r := R) (Nat.succ_pos k) (by omega)
    (hy.sub (diff_continuous d r m hy))).trans (hu.trans ?_)
  have hi : (count d^k)⁻¹ ≤ δ := (inv_le_iff_one_le_mul₀ (by positivity)).mpr hδ
  have hl := loss_pos (k+1) m
  rw [div_eq_mul_inv]
  calc
    _ ≤ loss (k+1) m * ((C+C^2)*δ*H^(k+1)) := by gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment
