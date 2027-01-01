module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Barrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Rough
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Keep all lattice estimates on the same visit and the same real magnetic field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open Source.Motion (D)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

open Source (quadratic quadratic_nonneg)
open Source.Motion (Q Q_nonneg D_pos quadratic_atPoint quadratic_norm shiftTime atPoint)
open Source.Cap (gate gate_zero window window_range opposite_origin)
open Source.Lattice (quadratic_lower)
open Equator.Quiet.Sphere (chord)
variable {x y : Point 2} {n m j a b σ t v R B C H K s : ℝ}

variable {F G : Frame} {w w' : Window}

variable {L c u : ℝ} {z : Point 2}

variable {J W η U : ℝ}

variable {β δ : ℝ} {k : ℕ}

variable {T X : ℝ}

structure Input (F : Frame) (w : Window) (m X a β C J K H U : ℝ) (k : ℕ) : Prop where
  large : 100 ≤ m
  radius : X ∈ Icc (0:ℝ) (m/1000)
  amount : 0 ≤ a
  low : 1 ≤ K
  high : 1 ≤ H
  fixed : 1 ≤ U
  joint : ∀ σ ≥ (0:ℝ), Joint F w σ
  entire : ∀ σ ∈ Icc (exp (-X)) (exp X), Small F w m σ (K*a) ∧ Large F w m σ (H*a)
  origin : Origin F w m (C*a)
  variablePoint : ∀ σ ∈ Icc (exp (-X)) 1, ∀ L ∈ Icc 1 (exp (m/4)), σ*L^2 ≤ 1/C →
    ∀ v ∈ Icc 0 (σ*L^2), ∀ z : Point 2, ‖z‖ ∈ Icc (exp (-(9/10*m))) L →
    |raw F w v σ z - raw F w 0 0 z| ≤ C*a*σ^(15/16:ℝ)*L^β*‖z‖^(-(4:ℝ))
  separated : ∀ σ ∈ Icc (exp (-X)) 1, ∀ L ∈ Icc 1 (exp (m/4)), σ*L^2 ≤ 1/U →
    ∀ y : Point 2, ‖y‖ ∈ Icc L (exp m) →
    ∀ v ∈ Icc 0 (log (D σ y)), |Seam.k F w v σ y| ≤
      U*a*L^(-(k:ℝ))*σ^(-J)*(1+‖y‖)^(-(4:ℝ))

namespace Input
variable (h : Input F w m X a β C J K H U k)
include h

theorem band (hs : σ ∈ Icc (exp (-X)) (exp X)) : Band m m σ := by
  have he : X ≤ m/100 := by linarith only [h.large,h.radius.2]
  exact Band.diagonal h.large
    ⟨(exp_le_exp.mpr (neg_le_neg he)).trans hs.1,hs.2.trans (exp_le_exp.mpr he)⟩

theorem rough_bound (ht : T ≤ X) (hσ : σ ∈ Icc (exp (-T)) (exp X)) :
    |delay F w m σ| ≤ rough K H (exp (-T))*a*(1+σ) := by
  have hi : σ ∈ Icc (exp (-X)) (exp X) :=
    ⟨(exp_le_exp.mpr (neg_le_neg ht)).trans hσ.1,hσ.2⟩
  obtain ⟨hs,hl⟩ := h.entire σ hi
  exact baseline (h.band hi) (zero_le_one.trans h.low) (zero_le_one.trans h.high)
    h.amount hs hl (exp_pos _) hσ.1

end Input

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
