module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Agreement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Keep the exponential margins explicit while multiplying and adding the finite prices. -/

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

def Size (p y : ℝ) := |y| ≤ exp p

namespace Size

theorem of_nonneg (hy : 0 ≤ y₁) (he : y₁ ≤ exp p) : Size p y₁ := by
  rwa [Size,abs_of_nonneg hy]

theorem le (h : Size p y₁) : y₁ ≤ exp p := (le_abs_self _).trans h

theorem grow (h : Size p y₁) (hp : p ≤ p') : Size p' y₁ :=
  LE.le.trans h (exp_le_exp.mpr hp)

theorem abs (h : Size p y₁) : Size p |y₁| := by rwa [Size,abs_abs]

theorem exact_exp (p : ℝ) : Size p (exp p) := of_nonneg (exp_pos p).le le_rfl

theorem one : Size 0 1 := by simp [Size]

theorem mul (h : Size p y₁) (h' : Size p' y₂) : Size (p+p') (y₁*y₂) := by
  rw [Size,abs_mul,exp_add]
  exact mul_le_mul h h' (abs_nonneg _) (exp_pos _).le

theorem add (h : Size p y₁) (h' : Size p' y₂)
    (hp : p+1 ≤ e) (hp' : p'+1 ≤ e) : Size e (y₁+y₂) := by
  have hh : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
  have ht (a b : ℝ) (ha : Size a b) (he : a+1 ≤ e) : |b| * 2 ≤ exp e := by
    refine (mul_le_mul ha hh (by norm_num) (exp_pos _).le).trans ?_
    rw [← exp_add]
    exact exp_le_exp.mpr he
  exact (abs_add_le ..).trans (by linarith only [ht _ _ h hp,ht _ _ h' hp'])

theorem fixed (p a : ℝ) : Size (p*a) ((exp p)^a) := by rw [← exp_mul]; exact exact_exp _

theorem inverse (p : ℝ) : Size (-p) ((exp p)⁻¹) := by rw [← exp_neg]; exact exact_exp _

theorem nat (h : Size p y₁) (j : ℕ) : Size (j*p) (y₁^j) := by
  rw [Size,abs_pow,exp_natCast_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) h _

theorem eventually (x : ℝ) : ∀ᶠ m in atTop, Size m x :=
  tendsto_exp_atTop.eventually (eventually_ge_atTop _)

end Size

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
