module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Stack

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Expansion

/-! The first insertion has a quadratic error uniform in the temperature and remote normalization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test

open Collision Filter
open Collision.Projection (base unitAt)
open Collision.Ring (Stack)
open Replica.Free (Legs)
open Replica.Layer (penalty penalty_nonneg)
open Collision.Probe (extra apply_extra Ends Ratio Difference heightAt base_screen_at toll_range charged_pos)

variable {ν : Path} {z : UnitFn} {Γ : Ring.Gauge}

theorem expansion_at {Q : BudgetAt ν z Γ} (W : Peak.Windows) (k : ℕ)
    (hc : Γ.rate W.r ≤ Q.C) (hQ : 1 ≤ Q.T) {H : ℝ} (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R t : ℝ}, 10 ≤ R → Ratio Γ k H R → Q.M * |t| ≤ 1/16 →
      ∀ᶠ n : ℕ in Γ.net, ∀ {P N : Legs}, Ends W R W.r n k P N →
        Difference W n (extra (ν n) z (base W t) n P N) (extra (ν n) z Stack.empty n P N) t
          (C * unitAt Γ R k * t^2) := by
  let d := 2*(k+2)+1
  let C := penalty d Q.T * Q.M^2 * (32 ^ (d+d) * heightAt W Γ)
  have hpos : 0 < max 1 C := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨max 1 C * H, mul_pos hpos hH, ?_⟩
  intro R t hr hratio ht
  have hR : 0 < R := by linarith only [hr]
  have hV : ∀ v ∈ ({W.r, R} : Finset ℝ), 0 < v := by simp [W.pos, hR]
  have hp : (Stack.empty.push W.r W.first t).ValidAt Γ Q.C Q.M Q.T Q.η :=
    (base_fits_at (Q := Q) W.pos hr hc hQ ht).strong.toPlanAt
  filter_upwards [(base_screen_at W hr Γ t k).filter_mono Γ.late, Return.Odd.step hp Q.control Q.capacity hV]
    with n hs he P N hends U V ho
  have hw := hs hends
  obtain ⟨hu,hv⟩ := ho.lengths hends
  rw [apply_extra]
  refine (he (toll_range W R n) (ho.front_at hw) hu hv).trans ?_
  refine (mul_le_mul_of_nonneg_left (ho.mass_le_at hends hR hw)
    (mul_nonneg (penalty_nonneg d Q.total) (sq_nonneg _))).trans ?_
  have hcharge := (mul_le_mul_of_nonneg_right (le_max_right 1 C)
    (charged_pos Γ hR k).le).trans (hratio.mul hpos.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcharge (sq_nonneg _))
  rw [mul_pow, sq_abs]
  unfold C d
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test
