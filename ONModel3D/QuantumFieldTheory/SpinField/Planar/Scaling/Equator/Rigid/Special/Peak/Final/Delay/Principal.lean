module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Weighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Obtain the leading term on a common stationary disk for all neighboring curvatures. -/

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

namespace Control
variable (h : Control F w m σ L a η C)
include h

theorem principal (hf : Joint F w σ) (z : Point 2) :
    |finish F w m σ L z - σ*leading F w m L z| ≤
      remainder C*a*σ*(η*L^6)*Delay.weight ‖z‖ := by
  have hp := h.cut.band.pos
  have ht : 0 ≤ η := le_trans (by positivity) h.relative.1
  have ha := h.amount
  have hc := remainder_nonneg h.price
  by_cases hz : z ∈ zone m L
  · obtain ⟨u,hu,he⟩ := crossing (Q_nonneg hp.le z)
    have hq : Q σ z ≤ σ*L^2 := mul_le_mul_of_nonneg_left
      ((quadratic_norm z).trans (pow_le_pow_left₀ (norm_nonneg z) hz.2 2)) hp.le
    have hi : Continuous (fun v => raw F w v σ z) :=
      Continuous.comp (f := fun v : ℝ => (v,z)) hf.raw_continuous
        (continuous_id.prodMk continuous_const)
    rw [finish_eq hp hz hu.1 he,leading,Set.indicator_of_mem hz,← mul_assoc σ]
    refine le_trans ?_ (h.weight hz)
    exact first_order (a := Q σ z) (R := a*L^4*‖z‖^(-(4:ℝ))) (b := raw F w 0 0 z)
      hi (by positivity) h.price ⟨ht,h.relative.2⟩ (Q_nonneg hp.le z)
      (hq.trans h.relative.1) hu (duration (Q_nonneg hp.le z) hu he) (h.base z hz)
      fun v hv => h.change z hz v ⟨hv.1,hv.2.trans (hu.2.trans hq)⟩
  rw [finish_zero hz,leading,Set.indicator_of_notMem hz,mul_zero,sub_zero,abs_zero]
  exact mul_nonneg (by positivity) (weight_nonneg _)

theorem integrate (hf : Joint F w σ) (h₀ : Joint F w 0) :
    |(∫ x, start F w m σ L x) - σ*coefficient F w m L| ≤
      remainder C*a*σ*(η*L^6)*mass := by
  rw [h.cut.change hf,coefficient,← integral_const_mul,← integral_sub
    (h.cut.finish_integrable hf) ((h₀.leading m L).const_mul σ)]
  exact weigh fun z _ => h.principal hf z

end Control

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
