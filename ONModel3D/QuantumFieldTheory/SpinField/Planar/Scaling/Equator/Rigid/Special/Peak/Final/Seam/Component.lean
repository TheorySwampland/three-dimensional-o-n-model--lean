module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Modulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Control the short scalar cost and contact coefficient by separate powers of the opening. -/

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

def component (S : Scheme ν) (c : ℝ) :=
  Short.scalar S.data.P S.data.T S.data.C +
    Short.fee S.data.P S.data.T S.data.C S.data.K (modulus S*c) S.data.σ

theorem component_pos (S : Scheme ν) (hc : 0 ≤ c) : 0 ≤ component S c := by
  have hp := S.data.P.wall.pos
  have hk := S.cost
  exact add_nonneg (by unfold Short.scalar; positivity)
    (Short.fee_nonneg _ _ S.data.field hk S.data.pos (mul_nonneg (modulus_nonneg S) hc)
      S.data.exponent.1)

theorem component_le (S : Scheme ν) (hc : 1 ≤ c) :
    component S c ≤ component S 1*c := by
  have hp := mul_le_mul_of_nonneg_left hc (component_pos S (c := 0) le_rfl)
  simp only [component,mul_zero,mul_one] at hp ⊢
  rw [fee_linear]
  linarith only [hp]

theorem reference_le (S : Scheme ν) (hs : 0 ≤ s) :
    reference S s ≤ S.data.Q*exp (loss*s) := by
  have he := one_le_exp (mul_nonneg loss_pos.le hs)
  have hn := mul_le_mul_of_nonneg_left he
    (Source.Expansion.counter_nonneg S.data.T S.data.C 0)
  simp only [Source.Expansion.counter,abs_zero,add_zero] at hn
  rw [reference,Schedule.Q,Source.Expansion.counter,Source.Expansion.counter,
    abs_mul,abs_of_pos (exp_pos _)]
  linarith only [hn]

def toll (S : Scheme ν) :=
  component S 1 * 2 + S.B*S.data.P.magnetic*S.data.Q*S.data.T.margin

theorem toll_nonneg (S : Scheme ν) : 0 ≤ toll S := by
  have ht := component_pos S zero_le_one
  have hb := S.data.field
  have hp := S.data.P.magnetic_pos
  have hq : 0 ≤ S.data.Q := Source.Expansion.counter_nonneg ..
  have hm : 0 ≤ S.data.T.margin := le_trans (by norm_num) S.data.T.margin_ge
  unfold toll
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
