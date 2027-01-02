module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Request.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Locality.Start
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! A fixed multiple of the depth contains every requested distant center and a ring of radius one eighth of its distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Request

open Critical Filter Finset Real Reference WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Relay.Layout (Placed domain)
open Recovery.Letter (Sensor Word)
open TreeJet (Model)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open scoped Classical Topology

variable {m N j C k d L : ℕ} {ε σ H M G : ℝ}

open Survey (thickness)

theorem multiples (hm : 1 < width m) (G : ℝ) :
    ∀ᶠ C : ℕ in atTop, 1 ≤ C ∧ G ≤ C*log (width m) := by
  have h : 0 < log (width m) := log_pos (Nat.one_lt_cast.mpr hm)
  filter_upwards [eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (G/log (width m))] with C hc hG
  exact ⟨hc,(div_le_iff₀ h).mp hG⟩

theorem half_fits (hm : 1 < width m) (g k : ℕ) :
    ∀ᶠ j : ℕ in atTop, width m*(g*thickness k j) ≤ ⌊(width m:ℝ)^(j/2)*(1/8)⌋₊ := by
  have ht : Tendsto (fun j : ℕ => j/2) atTop atTop := tendsto_atTop.mpr fun n =>
    (eventually_ge_atTop (n*2)).mono fun j hj => (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hj
  have hp : 0 < (1:ℝ)/8 := by norm_num
  have hw : 1 < (width m:ℝ) := Nat.one_lt_cast.mpr hm
  filter_upwards [ht.eventually (Survey.fits hp hw (g*3^k) k),eventually_ge_atTop 2]
    with j h hj
  refine le_trans ?_ h
  rw [thickness,thickness,max_eq_right (show 1 ≤ j by omega),
    max_eq_right (show 1 ≤ j/2 by omega),mul_assoc g,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

theorem remote (hm : 1 < width m) (hN : 1 ≤ N) (hC : 1 ≤ C) (hG : G ≤ C*log (width m)) :
    ∀ᶠ j : ℕ in atTop, ∀ p : Site, (width m:ℝ)^(j/2) ≤ ‖p‖ → ‖p‖ ≤ exp (G*j) →
      ∃ d : ℕ, 8*(d:ℝ) ≤ ‖p‖ ∧ ‖p‖ ≤ 16*d ∧ j^(4*N+8) ≤ d ∧
        d ≤ width m*width m^(C*j) ∧ Placed m N (C*j) d p := by
  have hw : 1 < (width m:ℝ) := Nat.one_lt_cast.mpr hm
  filter_upwards [half_fits hm 1 (4*N+8),half_fits hm (32*C^(N*4)) (N*4),
    eventually_ge_atTop (25*width m),eventually_ge_atTop 2] with j h₁ h₂ hj h₃ p hl hu
  have hj' : 1 ≤ j := by omega
  have hJ : j ≤ C*j := Nat.le_mul_of_pos_left _ hC
  let d := ⌊‖p‖ / 8⌋₊
  have hd : ⌊(width m:ℝ)^(j/2)*(1/8)⌋₊ ≤ d := Nat.floor_mono
    (by rw [mul_one_div]; exact div_le_div_of_nonneg_right hl (by norm_num))
  rw [thickness,max_eq_right hj',one_mul] at h₁
  have hlow : j^(4*N+8) ≤ d := (Nat.le_mul_of_pos_left _ hm.le).trans (h₁.trans hd)
  have hd' : (1:ℝ) ≤ d := Nat.one_le_cast.mpr ((one_le_pow₀ hj').trans hlow)
  have h₄ : (d:ℝ) ≤ ‖p‖/8 := Nat.floor_le (by positivity)
  have h₅ : ‖p‖/8 < (d:ℝ)+1 := Nat.lt_floor_add_one _
  have h₆ : ‖p‖ ≤ (width m:ℝ)^(C*j) := by
    refine hu.trans ((exp_le_exp.mpr (mul_le_mul_of_nonneg_right hG (Nat.cast_nonneg _))).trans_eq ?_)
    rw [mul_right_comm,← Nat.cast_mul,exp_natCast_mul,exp_log (one_pos.trans hw)]
  refine ⟨d,by linarith only [h₄],by linarith only [h₅,hd'],hlow,?_,hN,hj.trans hJ,⟨hm,?_⟩,?_⟩
  · refine le_trans ?_ (Nat.le_mul_of_pos_left _ hm.le)
    exact_mod_cast (by linarith only [h₄,h₆,hd'] : (d:ℝ) ≤ (width m:ℝ)^(C*j))
  · rw [thickness,max_eq_right (one_le_pow₀ (hj'.trans hJ)),← pow_mul,mul_pow,← mul_assoc 32]
    rw [thickness,max_eq_right hj'] at h₂
    exact h₂.trans hd
  rw [Layout.size,Nat.cast_mul,Nat.cast_pow]
  have ht : (2:ℝ) ≤ (↑(C*j):ℝ) := by exact_mod_cast h₃.trans hJ
  linarith only [h₄,h₆,hd',mul_le_mul_of_nonneg_right ht (pow_nonneg (Nat.cast_nonneg (α := ℝ)
    (width m)) (C*j))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Request
end
