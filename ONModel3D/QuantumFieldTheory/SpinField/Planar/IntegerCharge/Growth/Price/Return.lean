module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price.Control

/-! On either return filter, the price is uniformly bounded by a
constant times the true reading anywhere in a fixed enlargement
of the corresponding annulus. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price

open Filter NonGaussian QFTInfra.Foundation
open Scaling.FirstZero.Return (Tail)
open Scaling.FirstZero.Orbit (Cycle reading)
open Scaling.Collision.Pole (tip tip_ne_zero)
open Harmonic.Spatial (unit unit_pos)
open scoped Topology

variable {ν : History.State} (A : Sample.Family ν) {q : Cycle} (ho : Sample.Recurrent A q)

include ho

private theorem estimate {L : Filter ℕ} {v : ℕ → Tail} {r : ℕ → ℝ}
    (hv : ∀ᶠ n in L, A.E ∈ (v n).val) (hr : ∀ n, 0 < r n)
    (hs : ∀ n, A.E ∈ (v n).val → ∀ {t}, 0 < t →
      profile A q.main (r n * t) = profile A q.main (r n) * profile A (v n) t)
    {B : ℝ} (hB : 0 < B)
    (ht : Tendsto (fun n => profile A (v n) B) L (𝓝 (profile A q.main B))) :
    ∃ C : ℝ, 256 ≤ C ∧ ∀ᶠ n in L,
      envelope (profile A q.main) (r n) ≤ C * profile A q.main (B * r n) := by
  obtain ⟨K,hK,hk⟩ := unit_bound A
  have hg := shape A ho.visits.centre
  have hp := hg.pos hB
  let C := max 256 (K / (profile A q.main B / 2))
  have hc : 256 ≤ C := le_max_left ..
  refine ⟨C,hc,?_⟩
  filter_upwards [hv,ht.eventually_const_lt (half_lt_self hp)] with n hn hlow
  have h₁ := hg.rescale (shape A hn) (hr n) (fun _ => hs n hn) zero_lt_one
  have h₂ : K ≤ C * profile A (v n) B := by
    exact ((div_le_iff₀ (half_pos hp)).mp (le_max_right ..)).trans
      (mul_le_mul_of_nonneg_left hlow.le (le_trans (by norm_num) hc))
  rw [mul_one] at h₁
  rw [h₁,mul_comm B,hs n hn hB,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left ((hk hn).trans h₂) (hg.pos (hr n)).le

theorem inside {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 256 ≤ C ∧ ∀ᶠ r in (q.radial : Filter ℝ),
      envelope (profile A q.main) r ≤ C * profile A q.main (B * r) := by
  have hv := (ho.moments 1 0 (B • tip) (smul_ne_zero hB.ne' tip_ne_zero).symm).inward
  obtain ⟨C,hC,h⟩ := estimate A ho ho.visits.inward unit_pos
    (fun m he _ => profile_down A q.main m he) hB hv
  exact ⟨C,hC,by rw [Cycle.radial,Ultrafilter.coe_map,eventually_map]; exact h⟩

theorem outside {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 256 ≤ C ∧ ∀ᶠ r in q.far,
      envelope (profile A q.main) r ≤ C * profile A q.main (B * r) := by
  have hv := (ho.moments 1 0 (B • tip) (smul_ne_zero hB.ne' tip_ne_zero).symm).outward
  exact estimate A ho ho.visits.outward (r := fun n => (2:ℝ)^n)
    (pow_pos zero_lt_two) (fun m he _ => profile_up A q.main m he) hB hv

theorem inner_shell :
    ∃ C : ℝ, 256 ≤ C ∧ ∀ᶠ r in (q.radial : Filter ℝ), (gauge A ho).Comparable r C := by
  obtain ⟨C,hC,h⟩ := inside A ho (show (0:ℝ) < 4 by norm_num)
  refine ⟨C,hC,h.mono fun _ hr {_} hs hs' =>
    hr.trans (mul_le_mul_of_nonneg_left (profile_anti A q.main hs hs') (by linarith only [hC]))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price
