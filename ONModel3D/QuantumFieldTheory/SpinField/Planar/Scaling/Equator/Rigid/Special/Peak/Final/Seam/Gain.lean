module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Oscillation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Factor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! At the current magnetic unit the true source has a pointwise quadratic tail. -/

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

theorem length_zero (σ : ℝ) (x : Point 2) :
    Single.length 0 σ 0 x = log (D σ x) := by simp [Single.length]

theorem zero_length (σ : ℝ) : Single.length 0 σ 0 0 = 0 := by
  rw [length_zero]
  simp [D,Source.Motion.Q,Source.Motion.quadratic_dot]

theorem amplitude_bound (hb : scalePrice ν K) (ha : 0 ≤ a) (t : ℝ) :
    gain ν t (exp a) ≤ K * (exp a)^(-(9/4:ℝ)) := by
  rw [gain,log_exp]
  refine (mul_le_mul_of_nonneg_left (hb.2 t a ha).2 (by positivity :
    0 ≤ ((exp a)^3)⁻¹)).trans_eq ?_
  rw [mul_left_comm,← exp_natCast_mul,← exp_neg,← exp_add,← exp_mul]
  push_cast
  ring_nf

theorem value_source (hb : scalePrice F.ν K) (hs : 0 < σ) (w : Window) (x : Point 2) :
    Single.field F w 0 σ 0 x ∈ Icc (0:ℝ) (K * (1+σ*Source.quadratic x)^(-(9/4:ℝ))) := by
  have he := length_zero σ x
  have hp := gain_pos (ν := F.ν) (t := F.t) (exp_pos (Single.length 0 σ 0 x))
  have hv := cut_mem w.f (x+0)
  refine ⟨mul_nonneg hv.1 hp.le,(mul_le_of_le_one_left hp.le hv.2).trans ?_⟩
  have hi : 0 ≤ Single.length 0 σ 0 x := by
    rw [he]
    exact log_nonneg (le_add_of_nonneg_right (Q_nonneg hs.le x))
  refine (amplitude_bound hb hi F.t).trans_eq ?_
  rw [he,exp_log (D_pos hs.le _)]
  rfl

theorem drive_bound (hb : scalePrice F.ν K) (hc : ∀ t, |codim F.ν t| ≤ H)
    (hs : 0 < σ) (w : Window) (x : Point 2) :
    |drive F (Single.field F w 0 σ 0) (Single.length 0 σ 0) (-x)| ≤
      H*K*(1+σ*Source.quadratic x)^(-(9/4:ℝ)) := by
  have hf := value_source hb hs w (-x)
  have hp : Source.quadratic (-x) = Source.quadratic x := by simp [Source.Motion.quadratic_dot]
  rw [hp] at hf
  rw [drive,abs_mul,abs_neg,abs_of_nonneg hf.1,mul_assoc]
  exact mul_le_mul (hc _) hf.2 hf.1 ((abs_nonneg _).trans (hc 0))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
