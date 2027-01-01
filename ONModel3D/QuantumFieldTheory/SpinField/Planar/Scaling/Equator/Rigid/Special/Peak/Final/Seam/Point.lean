module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Keep the exact coefficient at the marked origin and replace the smoothed spin by a bare spin. -/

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

open QFTInfra.LatticeMaximalCorrelation (shift_zero)
open Source.Insertion (point_bounded)
open Source.Expansion (counter counter_le)
variable {S : Scheme F.ν}

def reference (S : Scheme ν) (s : ℝ) := counter S.data.T S.data.C (S.data.D * exp (loss*s))

theorem field_at_zero (hw : 1 ≤ w.f) :
    Single.field F w 0 σ 0 0 = 1 := by
  have hv := (amp_pos F.ν F.t).ne'
  simp [Single.field,Frame.source,Single.window,cut_one (zero_lt_one.trans_le hw)
    (show ‖(0:Point 2)‖ ≤ w.f by simpa using zero_le_one.trans hw),zero_length,gain,hv]

theorem Receiver.reference_at (h : Receiver F w S a q M l s) (hu : l ≤ u) (he : u ≤ 1) :
    |(F.count u-(3-codim F.ν F.t))/a| ≤ Seam.reference S s*u⁻¹ := by
  have hc : |F.correction 1 0 0/a| ≤ S.data.D * exp (loss*s) := h.reference
  have hi := counter_le h.chain hc ⟨hu,le_rfl⟩ he S.data.T
  simpa only [Seam.reference,Frame.correction_eq,Frame.coefficient,Pi.zero_apply,add_zero,rpow_neg_one] using hi

theorem point_gap {P : Pricing F.ν B} (h : F.Ready P u) (hf : PositiveSource f B)
    (hh : F.ρ ≤ u^4) :
    Paid (F.region 0 u) (F.site f) (F.mask u 0 f (F.point 0) - F.mask u 0 f F.bare)
      (P.A*P.K*u^((3:ℝ)/2)) := by
  have hp := h.point ⟨h.room,le_rfl⟩
  have hu := h.positive
  have hu' : u ≤ 1 := by linarith only [h.small]
  have hk := P.spin.positive
  have ht := P.wall.pos
  have hx := h.paid_terminal le_rfl h.small hf ((point_bounded h.smooth 0).sub F.bare_bounded)
    (fun _ _ e => congrArg₂ (· - ·) (Frame.point_support h.smooth hp.1 e) (F.bare_support _ e)) 0
  rw [shift_zero,Frame.mask_sub] at hx
  refine hx.mono ((mul_le_mul_of_nonneg_left hp.2.1 ht.le).trans ?_)
  rw [mul_assoc P.A P.K]
  refine mul_le_mul_of_nonneg_left ?_ ht.le
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hk.le
  have he : F.ρ/u ≤ u^3 := (div_le_iff₀ hu).mpr (by rw [← pow_succ]; exact hh)
  refine (mul_le_mul_of_nonneg_right he (rpow_nonneg hu.le _)).trans ?_
  rw [← rpow_natCast,← rpow_add hu]
  exact rpow_le_rpow_of_exponent_ge hu hu' (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
