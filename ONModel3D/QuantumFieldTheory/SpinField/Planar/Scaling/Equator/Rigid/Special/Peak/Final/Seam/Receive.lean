module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Deliver the same sensor and insertion estimates at every allowed logarithmic time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

open WallFilter (m Polar Reading)
open Equator.Quiet.Profile.Insertion (Rate Pricing PositiveSource)
variable {M K H J α ε q l b₁ n : ℝ}

open Source (quadratic quadratic_nonneg)
open Source.Motion (D D_pos Q_nonneg)
open Source.Lattice (scalePrice)
open Equator.Quiet.Profile.Insertion (cut_mem cut_one)
variable {ν : Construction.Mesh.Grid.Law} {σ : ℝ}

open Price (Paid)
open Source.Representation
open Source.Expansion (Schedule actual corrected)
open Source.Cloud (Slice)
variable {C B δ γ : ℝ}

namespace Room

variable {S : Scheme F.ν} (h : Room F w S M c a q)
include h

theorem receive (hs : 0 ≤ s) (hh : s ≤ M/2) (hd : 8*s ≤ c*M)
    (hu : w.v ≤ exp (-s)*w.u) (hl : 1 ≤ exp (-s)*w.f) :
    Receiver (rebase F s) (resize w s) S (amplitude a q s) q (c/2*M) w.v s := by
  obtain ⟨hp,ht⟩ := h.prepared hs
  have hm := (le_max_right ..).trans h.fine
  have hw := h.base
  have hr := zero_lt_one.trans_le (show (1:ℝ) ≤ F.ρ*exp F.t from by
    rw [← resolution F s]; exact hp.large)
  refine ⟨hw.slice hs hd,hp,?_,hu,ht,hl,hs,h.power,?_,?_⟩
  · intro x hx
    have h₁ : (rebase F s).Ready S.data.P (2*S.data.P.U*(rebase F s).ρ) :=
      ⟨hp.time,hp.smooth,hp.fine,
        mul_le_mul_of_nonneg_right (by linarith only [S.data.P.spin.size]) hp.smooth.le,
        by linarith only [ht,hp.small]⟩
    refine Transport.Gradient.point_input h₁ S.value le_rfl ?_ hx
    apply Nat.cast_le (α := ℝ) |>.mp
    refine le_trans ?_ (Nat.le_ceil _)
    rw [mul_assoc,resolution]
    linarith only [hm,hr]
  · obtain ⟨J,hJ,hj,h₀⟩ := h.count
    have hv : w.v ≤ exp (-s) :=
      hu.trans (mul_le_of_le_one_right (exp_pos _).le
        (h.ordered.trans ((open_mem S).2.trans (by unfold width; norm_num))))
    have he := correction_price (ω := 0) hw S.data.T hs hd hv loss_pos h.speed
      hJ.le (le_refl 0) (by
        simp only [Pi.zero_apply,add_zero]
        simpa only [abs_of_nonneg hs] using h₀ s (by rwa [abs_of_nonneg hs]))
    simp only [Frame.correction_eq,Pi.zero_apply,add_zero,← hj] at he
    exact he
  have h₁ : (S.n:ℝ) ≤ F.ρ*exp F.t :=
    (le_max_of_le_left (le_max_right ..)).trans h.fine
  rw [← resolution F s] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_right (hp.radius.trans hp.room) (exp_pos _).le)

theorem exterior (hs : 0 ≤ s) (hh : s ≤ M/2) (hd : 8*s ≤ c*M)
    (hu : w.v ≤ exp (-s)*w.u) (hl : 1 ≤ exp (-s)*w.f)
    (hσ : 0 < σ) (hx : 1 ≤ ‖x‖) :
    |k F w s σ x| ≤ |outerCost S| * a*(1+σ)*exp (s/32)*
      (1+σ*Source.quadratic x)^(-(9/4:ℝ)) := by
  have hi := h.receive hs hh hd hu hl
  have hw : (resize w s).u ≤ opening S :=
    (mul_le_of_le_one_left ((exp_pos _).le.trans (h.base.radius.trans h.margin))
      (exp_le_one_iff.mpr (neg_nonpos.mpr hs))).trans h.ordered
  have hρ := hi.prepared.radius.trans hi.prepared.room
  have he := hi.exterior hσ hw (by linarith only [hi.prepared.small,hρ]) hx
  rw [k_rebase,zero_add] at he
  have ha := h.base.size
  have hr := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hσ.le (Source.quadratic_nonneg x))
  have hg : exp (q*s) * exp (loss*s) ≤ exp (s/32) := by
    rw [← exp_add,exp_le_exp]
    have hb := mul_le_mul_of_nonneg_right h.speed hs
    unfold loss at *
    linarith only [hb]
  have h₁ := le_abs_self (outerCost S)
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [growth,amplitude]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ a*exp (q*s)))
    (by positivity : 0 ≤ (1+σ)*exp (loss*s))).trans ?_
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hg (by positivity))

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
