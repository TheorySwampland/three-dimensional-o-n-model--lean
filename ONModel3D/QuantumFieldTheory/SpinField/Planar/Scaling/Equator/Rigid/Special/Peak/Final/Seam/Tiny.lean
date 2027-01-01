module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Match
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Return the short-distance estimate to the initial unit before integrating the delay. -/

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

open Equator.Quiet.Profile.Insertion

theorem tiny_time (hσ : 0 < σ) (hx : ‖x‖ ≤ 1)
    (hv : v ≤ log (D σ x)) : v ≤ log (1+σ) := by
  apply hv.trans
  refine log_le_log (D_pos hσ.le x) (add_le_add le_rfl ?_)
  exact mul_le_of_le_one_right hσ.le
    ((Source.Motion.quadratic_norm x).trans (pow_le_one₀ (norm_nonneg _) hx))

theorem tiny_loss (hσ : 0 < σ) (hx : ‖x‖ ≤ 1) (hv : v ∈ Icc 0 (log (D σ x)))
    (hq : q ≤ loss) :
    exp (q*v)*(1+σ)^(1/8:ℝ)*exp (loss*v) ≤ (1+σ)^(1/4:ℝ) := by
  have ht := tiny_time hσ hx hv.2
  have hu := mul_le_mul_of_nonneg_right hq hv.1
  have he := hv.1
  rw [← exp_log (by positivity : 0 < 1+σ),← exp_mul,← exp_mul,← exp_add,← exp_add,exp_le_exp]
  unfold loss at *
  linarith only [ht,hu,he]

theorem tiny {S' : Scheme F.ν} (hhh : Receiver (rebase F v) (resize w v) S' (amplitude a q v) q M l v)
    (hσ : 0 < σ) (ha : 0 ≤ a) (hq : q ≤ loss) (hx : ‖x‖ ∈ Ioc (0:ℝ) 1)
    (hw : w.u ≤ opening S'*‖x‖) (hv : v ∈ Icc 0 (log (D σ x))) :
    |k F w v σ x| ≤ |shortPrice S'| * a*(1+σ)^(1/4:ℝ)*‖x‖^(-(4:ℝ)) := by
  have hw' : (resize w v).u ≤ opening S'*‖x‖ := by
    have hu : 0 < exp (-v)*w.u := hhh.prepared.positive.trans_le hhh.limit
    have ht := pos_of_mul_pos_right hu (exp_pos _).le
    exact (mul_le_of_le_one_left ht.le (exp_le_one_iff.mpr (neg_nonpos.mpr hv.1))).trans hw
  have hi := hhh.close_sensor hσ hw' hx
  rw [k_rebase,zero_add,amplitude] at hi
  refine hi.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  calc
    _ ≤ |shortPrice S'| * (a*exp (q*v))*(1+σ)^(1/8:ℝ)*exp (loss*v) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (by positivity))
          (exp_pos _).le
    _ = |shortPrice S'| * a*(exp (q*v)*(1+σ)^(1/8:ℝ)*exp (loss*v)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (tiny_loss hσ hx.2 hv hq) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
