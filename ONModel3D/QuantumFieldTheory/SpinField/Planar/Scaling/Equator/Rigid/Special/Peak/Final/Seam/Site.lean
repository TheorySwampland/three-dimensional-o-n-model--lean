module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Cell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Place the magnetic mark at a common site, retaining its sub-cell offset for both fields. -/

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

def pointCost (S : Scheme ν) (d : ℝ) :=
  Wall.pointFee S.data.P S.probe * d^(-(3/4:ℝ))

def bareCost (S : Scheme ν) (u : ℝ) := Wall.spinFee S.data.P S.probe * u

def site (F : Frame) (x : Point 2) := Source.Lattice.siteAt F x

namespace Receiver

variable {S : Scheme F.ν}
variable (h : Receiver F w S a q M l s)
include h

theorem offset (x : Point 2) : ‖x - F.position (site F x)‖ ≤ F.ρ := by
  rw [← dist_eq_norm,dist_comm]
  exact (F.position_dist x).trans (by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    exact h.prepared.large)

theorem magnetic (hf : PositiveSource f S.B) (hd : l ≤ d) (hu : 8*d ≤ 1) (x : Point 2) :
    Paid (F.region (site F x) d) (F.site f) (F.point x) (pointCost S d) := by
  have hx := h.sensor _ (h.offset x)
  have he := hx.full (h.small.trans hd) hu hf (site F x)
  rw [← Frame.point_shift,sub_add_cancel] at he
  exact he

theorem bare (hf : PositiveSource f S.B) (hd : l ≤ u) (hu : 8*u ≤ 1) (hρ : F.ρ ≤ u^3)
    (x : Point 2) :
    Paid (F.region (site F x) u) (F.site f)
      (F.point x - F.mask u (site F x) f (shift (site F x) F.bare)) (bareCost S u) := by
  have ht := h.offset x
  have he := (Wall.sensor (h.sensor _ ht) ht (h.small.trans hd) hu hρ hf (site F x)).1
  rw [sub_add_cancel] at he
  exact he

theorem separated (hρ : F.ρ ≤ 1/2) (hx : 1 ≤ ‖x‖) :
    10^7 * (1/10^9:ℝ) ≤ ‖F.position (site F x)‖ := by
  linarith only [hρ,hx,h.offset x,norm_le_norm_sub_add x (F.position (site F x))]

end Receiver

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
