module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Factor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The true lattice point lies within one mesh length of the
integration variable. The fourth-power decay thus pays both
the linear moment and a summable spatial envelope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut cut_mem cut_zero)
open Critical Motion
open scoped Topology

open Diagonal (active_radius duration time_inside)

variable {u : Ultrafilter ℕ} {P : LengthPair} {F : ℕ → Frame} {w : ℕ → Window}
    {a τ σ : ℕ → ℝ} {t s ε n h d C H R T : ℝ} {x y : Point 2}

def weightTail (d : ℝ) (y : Point 2) := (1+‖y‖)^(-(3+d))

theorem weightTail_pos (d : ℝ) (y : Point 2) : 0 < weightTail d y := by
  unfold weightTail
  positivity

theorem distant_weight (hd : 0 < d) (hx : 1 ≤ ‖x‖) (hy : ‖y‖ ≤ ‖x‖ + 1) :
    ‖x‖ * ‖x‖^(-4-d) ≤ 3^(3+d) * weightTail d y := by
  have hx' := zero_lt_one.trans_le hx
  have he : (1+‖y‖)/3 ≤ ‖x‖ := by linarith only [hx,hy]
  have hp := rpow_le_rpow_of_nonpos (by positivity) he (by linarith only [hd] : -(3+d) ≤ 0)
  rw [div_rpow (by positivity) (by norm_num),rpow_neg (by norm_num : (0:ℝ) ≤ 3),
    div_inv_eq_mul,mul_comm] at hp
  refine le_trans (le_of_eq ?_) hp
  calc
    _ = ‖x‖^(1:ℝ) * ‖x‖^(-4-d) := by rw [rpow_one]
    _ = _ := by rw [← rpow_add hx',show (1:ℝ)+(-4-d) = -(3+d) by ring]

theorem PowerTail.distant (hD : PowerTail u F w a τ σ n h)
    (hF : Prepared u F w) (hu : (u : Filter ℕ) ≤ atTop)
    (ht : Tendsto τ u (𝓝 t)) (hs : Tendsto σ u (𝓝 s)) (hp : 0 < s) (H : WindowBound n)
    (ε : ℝ) :
    ∃ d > (0:ℝ), ∃ R > (0:ℝ), ∃ T > (0:ℝ), ∃ B > (0:ℝ),
      ∀ᶠ i in u, ∀ v ∈ Icc (0:ℝ) 1, ∀ x y : Point 2,
        let f := body (F i) (w i) (a i) (τ i) (σ i) ε n h
        (R < ‖x‖ → f ((v,x),y) = 0) ∧
        (T ≤ ‖y‖ → |f ((v,x),y)| ≤ B * weightTail d y) := by
  obtain ⟨d,hd,C,hC,L,hL,hw⟩ := hD
  obtain ⟨R,hR,hx⟩ := active_chart hs hp H
  obtain ⟨A,hA,hb⟩ := angular_bound hu ht hs hp n R
  let B := A*C*3^(3+d)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨d,hd,R,hR,L+1,by linarith only [hL],B,hB,?_⟩
  filter_upwards [hw,hx,hb,hF.fine.eventually_ge_atTop 0,hF.far.eventually_gt_atTop 0]
    with i hi hX ha ht' hl v hv x y
  intro f
  have he := mul_pos hB (weightTail_pos d y)
  by_cases hw' : Cap.window n (atPoint (σ i) x) = 0
  · have hz : f ((v,x),y) = 0 := by simp only [f,body,outer,hw',zero_mul]
    exact ⟨fun _ => hz,fun _ => by rw [hz,abs_zero]; exact he.le⟩
  have hr := hX x hw'
  refine ⟨fun hh => (hh.not_ge hr).elim,fun hy => ?_⟩
  let z := siteAt (F i) y
  let p := (F i).position z
  have hm : dist p y ≤ 1 := ((F i).position_dist y).trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht'))
  have hy' : ‖y‖ ≤ ‖p‖+1 := by
    have ht := dist_triangle y p 0
    rw [dist_zero_right,dist_zero_right,dist_comm y p] at ht
    linarith only [ht,hm]
  have hp' : L ≤ ‖p‖ := by linarith only [hy,hy']
  by_cases hm' : ‖p‖ ≤ 4*(w i).L
  · have hg := hi v hv x hw' z hp' hm'
    have ha' := ha v hv x hr p (zero_lt_one.trans_le (hL.trans hp'))
    refine (body_abs_le (F i) (w i) (a i) (τ i) (σ i) ε n h v x y).trans
      ((mul_le_mul ha' hg (abs_nonneg _) (by positivity)).trans ?_)
    calc
      _ = A*C*(‖p‖ * ‖p‖^(-4-d)) := by unfold p z; ring
      _ ≤ A*C*(3^(3+d)*weightTail d y) :=
        mul_le_mul_of_nonneg_left (distant_weight hd (hL.trans hp') hy') (by positivity)
      _ = _ := by unfold B; ring
  have hc := cut_zero hl (not_le.mp hm').le
  change cut (w i).L ((F i).position (siteAt (F i) y)) = 0 at hc
  simp only [f,body,entry,coefficient,hc,zero_mul,zero_div,mul_zero,abs_zero]
  exact he.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
