module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Allow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Tests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Pay for both standardized observations and dominate all aperture errors by an exponential in the annulus depth. -/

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

variable {m n p p' y₁ y₂ e j D₀ N Z : ℝ}

def common (T : Scheme ν) (m : ℝ) := exp (-(2*m))/T.data.T.margin

theorem common_eq (T : Scheme ν) (m : ℝ) :
    T.data.T.margin*common T m = exp (-(2*m)) :=
  mul_div_cancel₀ _ (by linarith only [T.data.T.margin_ge] : T.data.T.margin ≠ 0)

namespace Allow

variable {T : Scheme ν} (h : Allow T m)
include h

theorem opening : exp (-(3*m)) ≤ common T m := by
  have hp : 0 < T.data.T.margin := by linarith only [T.data.T.margin_ge]
  rw [common,le_div_iff₀ hp]
  refine (mul_le_mul_of_nonneg_left h.margin.le (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  ring_nf

omit h in
theorem smaller (T : Scheme ν) (m : ℝ) : common T m ≤ exp (-(2*m)) := by
  exact div_le_self (exp_pos _).le (by linarith only [T.data.T.margin_ge])

theorem aperture {p : ℝ} (hp : 0 ≤ p) : Size (3*m*p) ((common T m)^(-p)) := by
  have hi := (exp_pos _).trans_le h.opening
  refine Size.of_nonneg (by positivity) ?_
  refine (rpow_le_rpow_of_nonpos (exp_pos _) h.opening (neg_nonpos.mpr hp)).trans_eq ?_
  rw [← exp_mul,neg_mul_neg]

theorem budget (hs : s ≤ 4*m) (hσ : Size m σ) (ha : Size (2*m) a)
    (hn : 1024*m ≤ n) (hg : 1024*m ≤ n*T.data.σ) :
    Budget T a (common T m) (exp (-(2*m))) σ s (exp (-n)) (exp (20*m)) (exp (-(100*m))) := by
  have hm := h.large
  have hx := h.growing hs hσ
  refine ⟨?_,?_,?_,?_⟩
  · exact ((ha.mul ((h.full.mul hx).mul (h.aperture (by norm_num : (0:ℝ) ≤ 4)))).grow
      (by linarith only [hm] : _ ≤ 20*m)).le
  · exact ((h.point.mul (Size.fixed (-(2*m)) (-(3/4:ℝ)))).grow
      (by linarith only [hm] : _ ≤ 20*m)).le
  · have hi := (((h.fee.mul hx).mul (h.aperture (by norm_num : (0:ℝ) ≤ 5))).mul
      (Size.fixed (-n) (T.data.σ/2)))
    have hj := ((h.shifted hs).mul h.product).mul (Size.fixed (-n) (1/2))
    have he := hi.add hj (e := -(105*m)) (by linarith only [hm,hg])
      (by linarith only [hm,hn])
    exact ((ha.mul he).grow (by linarith only [hm] : _ ≤ -(100*m))).le
  exact ((h.spin.mul (Size.exact_exp (-n))).grow (by linarith only [hm,hn] :
    _ ≤ -(100*m))).le

theorem charges (hs : s ≤ 4*m) (ha : Size (2*m) a) (hn : 1024*m ≤ n) :
    Charges T a (exp (-n)) s (exp (5*n)) := by
  have hm := h.large
  refine ⟨?_,?_,?_,one_le_exp (by linarith only [hm,hn])⟩
  · exact (((h.test.mul ha).mul (Size.fixed (-n) (-(4:ℝ)))).grow
      (by linarith only [hm,hn] : _ ≤ 5*n)).le
  · exact ((((h.shifted hs).mul (Size.inverse (-n))).mul ha).grow
      (by linarith only [hm,hn] : _ ≤ 5*n)).le
  exact ((h.magnetic.mul (Size.fixed (-n) (-(3/4:ℝ)))).grow
    (by linarith only [hm,hn] : _ ≤ 5*n)).le

end Allow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
