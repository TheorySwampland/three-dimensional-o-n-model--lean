module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Fix one lower threshold in depth for all the constants of a wall schedule. -/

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

structure Allow (S : Scheme ν) (m : ℝ) : Prop where
  large : 4 ≤ m
  full : Size m S.data.full
  fee : Size m S.data.fee
  trace : Size m (counter S.data.T S.data.C 0)
  cost : Size m S.data.D
  product : Size m (S.data.P.A*S.data.P.K)
  point : Size m (Wall.pointFee S.data.P S.probe)
  spin : Size m (Wall.spinFee S.data.P S.probe)
  test : Size m (64^4*S.data.C)
  magnetic : Size m (2*S.data.P.K)
  margin : Size m S.data.T.margin
  edge : Size m S.data.K
  level : Size m S.B
  sensor : Size m S.data.N

theorem allow (S : Scheme ν) : ∀ᶠ m in atTop, Allow S m := by
  filter_upwards [eventually_ge_atTop (4:ℝ),Size.eventually S.data.full,
    Size.eventually S.data.fee,Size.eventually (counter S.data.T S.data.C 0),
    Size.eventually S.data.D,Size.eventually (S.data.P.A*S.data.P.K),
    Size.eventually (Wall.pointFee S.data.P S.probe),Size.eventually (Wall.spinFee S.data.P S.probe),
    Size.eventually (64^4*S.data.C),Size.eventually (2*S.data.P.K),Size.eventually S.data.T.margin,
    Size.eventually S.data.K,Size.eventually S.B,Size.eventually S.data.N]
    with m hm h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃
  exact ⟨hm,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃⟩

namespace Allow

variable {T : Scheme ν} (h : Allow T m)
include h

theorem shifted (hs : s ≤ 4*m) : Size (3*m) (reference T s) := by
  have ht := h.large
  have hi := h.trace.add (h.cost.mul (Size.exact_exp (loss*s))).abs
    (e := 3*m) (by linarith only [ht]) (by unfold loss; linarith only [ht,hs])
  simpa only [reference,counter,abs_zero,add_zero] using hi

theorem growing (hs : s ≤ 4*m) (hσ : Size m σ) : Size (3*m) (growth σ s) := by
  have ht := h.large
  have hh := Size.one.add hσ (e := 2*m) (by linarith only [ht]) (by linarith only [ht])
  exact (hh.mul (Size.exact_exp (loss*s))).grow (by unfold loss; linarith only [ht,hs])

end Allow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
