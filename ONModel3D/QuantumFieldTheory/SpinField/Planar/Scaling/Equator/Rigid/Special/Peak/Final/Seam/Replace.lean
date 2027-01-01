module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Compare the corrected posted observable with one bare spin in the same punctured field. -/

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

def spare (S : Scheme ν) (u s : ℝ) :=
  reference S s*(S.data.P.A*S.data.P.K)*u^((1:ℝ)/2)

theorem Receiver.replace (h : Receiver F w S a q M l s) (hσ : 0 < σ)
    (hu : l ≤ u) (he : 8*u ≤ 1) (hh : F.ρ ≤ u^4) :
    let f := Single.field F w 0 σ 0
    Paid (F.region 0 u) (F.site f)
      (corrected F a u u 0 (Single.length 0 σ 0) f - a⁻¹ • F.mask u 0 f (mark F u))
      (spare S u s) := by
  intro f
  let c := F.count u-(3-codim F.ν F.t)
  have heq : corrected F a u u 0 (Single.length 0 σ 0) f - a⁻¹ • F.mask u 0 f (mark F u) =
      (c/a) • (F.mask u 0 f F.bare - F.mask u 0 f (F.point 0)) := by
    have hf : f 0 = 1 := field_at_zero h.outer
    simp only [corrected,Source.Expansion.bulk,Source.Expansion.spin,shift_zero,Frame.correction_eq,
      Frame.coefficient,Frame.position_zero,zero_length,add_zero,hf,mul_one,mark,
      Frame.mask_sub,Frame.mask_smul,smul_sub,smul_smul,sub_sub_sub_cancel_left,c,div_eq_inv_mul]
  rw [heq]
  have hp := point_gap (h.prepared.extend hu he) (h.field hσ) hh
  have hi := h.prepared.positive.trans_le hu
  have hk := S.data.P.spin.positive
  have ht := S.data.P.wall.pos
  refine (hp.symm.smul (c/a)).mono ((mul_le_mul_of_nonneg_right
    (h.reference_at hu (by linarith only [he])) (by positivity)).trans_eq ?_)
  have hv : u⁻¹*u^((3:ℝ)/2) = u^((1:ℝ)/2) := by
    rw [← rpow_neg_one,← rpow_add hi]
    norm_num
  rw [spare,← hv]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
