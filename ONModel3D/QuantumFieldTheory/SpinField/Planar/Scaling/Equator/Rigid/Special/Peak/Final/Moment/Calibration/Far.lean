module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Calibration.Exterior
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! For a remote test, only sites in its unit ball remain. Pay for their actual lattice volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Asymmetric (Decay vacuum)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}
open Source.Cloud (leg)
open Source.Insertion (cov)
variable {r T U V X L : ℝ}
open Equator.Quiet.Profile.Price (Paid)
variable {b W k n : ℝ} {S : Shell F.ν B G}
open Equator.Quiet.Profile (Count)
open Equator.Quiet.Profile.Insertion (cut dyadicCost dyadicCost_ge)
open Source.Insertion (drift coefficient)
open Source.Distant (proximity proximity_price capacity capacity_pos bulk bulk_pos ball_price exterior_sum)
open scoped Classical
variable {ρ β η γ E P Z : ℝ} {x y : Point 2} {i : Fin 3} {J : Site → ℝ}
    {Y : Site → ℝ} {s : Finset Site}

theorem remote_site (h : Profile F w c x Y K β) (hx : 8*reach*depth c ≤ depth x)
    (hz : Y z ≠ 0) :
    dist (F.position z) x ≤ 1 ∧ reach ≤ ‖F.position z‖ ∧ depth x/4 ≤ proximity F c z := by
  have hr := reach_one
  have h₁ : 8*reach ≤ depth x := le_trans
    (le_mul_of_one_le_right (by positivity) (depth_one c)) hx
  have h₂ : 8*depth c ≤ depth x := le_trans
    (mul_le_mul_of_nonneg_right (by linarith only [hr]) (depth_pos c).le) hx
  have hs := (h.localized z hz).resolve_left (by unfold depth at h₁; linarith only [h₁,hr])
  have hk := norm_le_norm_sub_add x (F.position z)
  rw [← dist_eq_norm,dist_comm] at hk
  refine ⟨hs,?_,le_min ?_ ?_⟩
  · unfold depth at h₁
    linarith only [hk,h₁,hr,hs]
  · unfold depth at h₁ ⊢
    linarith only [hk,h₁,hr,hs]
  have hc := norm_le_norm_sub_add (F.position z) c
  rw [← dist_eq_norm] at hc
  unfold depth at h₁ h₂ ⊢
  linarith only [hc,hk,hs,h₁,h₂,hr]

theorem remote_rate (hs : depth x/4 ≤ T) (ht : 1 ≤ T) (hβ : 0 < β) :
    T^(-3-β) ≤ 4^(5/2:ℝ) * depth x^(-(5/2:ℝ)) := by
  refine (rpow_le_rpow_of_exponent_le ht (by linarith only [hβ] :
    -3-β ≤ -(5/2:ℝ))).trans ?_
  refine (rpow_le_rpow_of_nonpos (div_pos (depth_pos x) (by norm_num)) hs
    (by norm_num : -(5/2:ℝ) ≤ 0)).trans_eq ?_
  rw [div_rpow (depth_pos _).le (by norm_num),rpow_neg (by norm_num : (0:ℝ) ≤ 4),
    div_inv_eq_mul,mul_comm]

theorem sensor_far (h : Profile F w c x Y K β) (hj : ∀ z, |J z| ≤ 1)
    (hx : 8*reach*depth c ≤ depth x) (i : Fin 3) :
    |∑ z ∈ box (F.extent w.L), record F w J Y i z| ≤
      capacity*4^(5/2:ℝ)*K*depth x^(-(5/2:ℝ)) := by
  let V := (box (F.extent w.L)).filter fun z => Y z ≠ 0
  have ht := h.nonneg
  have hb := bulk_pos F
  have hd := depth_pos x
  have hp := ball_price h.positive x (le_refl (1:ℝ)) (D := V) fun z hz =>
    (remote_site h hx (Finset.mem_filter.mp hz).2).1
  rw [one_pow,mul_one] at hp
  have hv : (∑ z ∈ box (F.extent w.L), record F w J Y i z) =
      ∑ z ∈ V, record F w J Y i z := by
    unfold V
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : Y z = 0 <;> simp [record,hz]
  rw [hv]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ _z ∈ V, K*bulk F*(4^(5/2:ℝ)*depth x^(-(5/2:ℝ))))
    (Finset.sum_le_sum fun z hz => ?_) ?_)
  · obtain ⟨_,hk,hs⟩ := remote_site h hx (Finset.mem_filter.mp hz).2
    exact (remote_record h hj i hk).trans (mul_le_mul_of_nonneg_left
      (remote_rate hs (proximity_one hk c) h.power) (by positivity))
  rw [Finset.sum_const,nsmul_eq_mul]
  exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right hp
    (by positivity : 0 ≤ 4^(5/2:ℝ)*K*depth x^(-(5/2:ℝ)))).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration
end
