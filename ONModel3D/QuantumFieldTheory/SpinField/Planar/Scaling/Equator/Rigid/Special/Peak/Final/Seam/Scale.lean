module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Source
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Reserve the total variation scale before fixing the common comparison aperture. -/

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

variable {m n p p' y₁ y₂ e j D₀ N Z A : ℝ}

def upper (N : ℝ) := exp (105/100*N)
def lower (N : ℝ) := exp (98/100*N)
def mesh (N : ℝ) := exp (-(10*N))
def fieldError (N m : ℝ) :=
  exp (42*m)*lower N^(-(17/4:ℝ)) + exp (42*m)*(2*mesh N)

theorem variation (hm : 100 ≤ m) (hn : 1024*m ≤ n) (hN : 1024*n ≤ N)
    (hh : Size m H) (hj : Size m J) (hk : Size m K) :
    (9*upper N)^3*(3*(fieldError N m + 2*(H*(J/exp (-n)*(2*mesh N))))*K) ≤ exp (-(N/2)) := by
  have ht := Size.small hm (by norm_num : |(2:ℝ)| ≤ 32)
  have ha := Size.small hm (by norm_num : |(3:ℝ)| ≤ 32)
  have hb := Size.small hm (by norm_num : |(9:ℝ)| ≤ 32)
  have hρ : Size (m + -(10*N)) (2*mesh N) := ht.mul (Size.exact_exp _)
  have hl := (Size.exact_exp (42*m)).mul (Size.fixed (98/100*N) (-(17/4:ℝ)))
  have hi := (Size.exact_exp (42*m)).mul hρ
  have he : Size (-(4*N)) (fieldError N m) := hl.add hi
    (by linarith only [hm,hn,hN]) (by linarith only [hm,hn,hN])
  have hJ : Size (m + -(-n)) (J/exp (-n)) := by
    rw [div_eq_mul_inv]
    exact hj.mul (Size.inverse _)
  have hd := ht.mul (hh.mul (hJ.mul hρ))
  have hg := he.add hd (e := -(39/10*N)) (by linarith only [hm,hn,hN])
    (by linarith only [hm,hn,hN])
  have hf := ((hb.mul (Size.exact_exp (105/100*N))).nat 3).mul ((ha.mul hg).mul hk)
  exact (hf.grow (by push_cast; linarith only [hm,hn,hN] : _ ≤ -(N/2))).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
