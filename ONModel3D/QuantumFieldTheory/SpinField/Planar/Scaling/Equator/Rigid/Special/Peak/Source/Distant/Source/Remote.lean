module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Source.Charge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Away from the translated source and any active probe the
amplitude and the local Hölder modulus share the exponent 17/4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Field

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {w : Window}
    {A B L ρ K M a δ ε t : ℝ} {x y c : Point 2} {f g ω : Point 2 → ℝ}
    {G : Primitive.Control}

variable {H M' d m r b k σ : ℝ} {z : Site}

def expense (K L : ℝ) := (price K * (8*L^2)^3 + 1) * 4^(17/4:ℝ)

theorem expense_pos (h : 1 ≤ K) (L : ℝ) : 0 < expense K L := by
  have := price_pos h
  unfold expense
  positivity

theorem distance_power (hk : 0 < k) (he : k/4 ≤ t) :
    t^(-(17/4:ℝ)) ≤ 4^(17/4:ℝ) * k^(-(17/4:ℝ)) := by
  refine (rpow_le_rpow_of_nonpos (by positivity : (0:ℝ) < k/4) he (by norm_num :
    -(17/4:ℝ) ≤ 0)).trans_eq ?_
  rw [div_rpow hk.le (by norm_num),div_eq_mul_inv,← rpow_neg (by norm_num : (0:ℝ) ≤ 4),
    neg_neg,mul_comm]

theorem remote (h : Optics.Constants F.ν K) (e : Shape 1 ρ L c ω)
    (hr : Range 1 ρ L c x m) (hw : 1 ≤ w.f) (hn : 0 ≤ g) (ht : t ∈ Icc (0:ℝ) 1)
    (hc : 4*depth c ≤ k) (hy : k/2 ≤ ‖y‖) (hg : light g y) :
    At (F.source (cut w.f) ω + t • g) y (expense K L*k^(-(17/4:ℝ))) := by
  have hk : 0 < k := by linarith only [depth_pos c,hc]
  have hl : k/4 ≤ depth (y-c) := by
    unfold depth at hc ⊢
    linarith only [hc,hy,norm_le_norm_sub_add y c]
  have hi := price_pos h.price.1
  have hu := distance_power hk hl
  have hv := distance_power hk (show k/4 ≤ ‖y‖ by linarith only [hy,hk])
  have h₀ : Chart.tail L c y ≤ (8*L^2)^3*(4^(17/4:ℝ)*k^(-(17/4:ℝ))) :=
    (min_le_right ..).trans (mul_le_mul_of_nonneg_left hu (by positivity))
  refine ((base h e hr hw y).perturb hg hn ht).mono ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left h₀ hi.le) hv).trans_eq (by unfold expense; ring)

theorem charge (h : Optics.Constants F.ν K) (e : Shape 1 ρ L c ω)
    (hr : Range 1 ρ L c x m) (hw : 1 ≤ w.f) (hn : 0 ≤ g) (ht : t ∈ Icc (0:ℝ) 1)
    (hc : 4*depth c ≤ k) (hy : k/2 ≤ ‖y‖) (hg : light g y)
    (he : expense K L ≤ k^δ) :
    At (F.source (cut w.f) ω + t • g) y (k^(-(17/4:ℝ)+δ)) := by
  have hk : 0 < k := by linarith only [depth_pos c,hc]
  refine (remote h e hr hw hn ht hc hy hg).mono ?_
  rw [rpow_add hk,mul_comm (k^(-(17/4:ℝ)))]
  exact mul_le_mul_of_nonneg_right he (rpow_nonneg hk.le _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Field
end
