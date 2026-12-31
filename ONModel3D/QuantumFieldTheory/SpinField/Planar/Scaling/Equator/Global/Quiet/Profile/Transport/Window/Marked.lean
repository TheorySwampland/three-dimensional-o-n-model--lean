module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Axis.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Window.Error
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Ring

/-! Enlarge the prediction radius of the error in the derivative
leg. In the scalar leg the tensor sits on a disjoint annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Equator.Trace.Source.Local.Report.External
open Selection.Observation.Estimate.Discrete.Common
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative tsupport_axisDerivative_subset)
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Topology ContDiff

variable {ν : Grid.Law} {z : Spacing → Spacing} {n r : ℕ}
    {f : RealTest} {h D : ℝ} {X : Observable} {i : Fin 3} {d : Fin 2}
open Rigid.Special.WallFilter
open Selection.Observation.Estimate.Discrete (Raw)
variable {U : Raw} {B C K : ℝ}

open Thermal.Exclusion.Wall.Prediction (pin)
open Selection.Network.Eliminate.Origin.Cap

theorem Room.index_pos (hr : Room n) : 0 < n := by
  have := hr.inner_le
  have := hr.inner_pos
  omega

theorem Room.reach (hr : Room n) (hw : 16*n ≤ r) : inner n + 3*n ≤ r := by
  have := hr.inner_le
  omega

theorem Stream.local_read (s : Stream i) (hr : Room n) (hw : 16*n ≤ r)
    (hu : Linear.Entries (inner n) U D) :
    IsBoundedObservable (s.read n U) ∧ DependsOn (s.read n U) (box r : Set Site) := by
  rw [← s.read_eq hr.index_pos]
  have hb (a) : IsBoundedObservable (array n U (Linear.strain n s.P) a) :=
    (hu.contract _).1.smul _
  have hs (a) : DependsOn (array n U (Linear.strain n s.P) a) (box (inner n) : Set Site) :=
    fun _ _ e => congrArg ((n:ℝ)^3 * ·) ((hu.contract _).2 e)
  exact ⟨Score.assemble_bounded (bounded_restrict _ hb) _,
    Score.assemble_support (local_restrict _ hs) (hr.reach hw)⟩

theorem Stream.marked (s : Stream i) :
    ∃ C > (0:ℝ), ∀ {n r : ℕ} {U : Raw} {X : Observable} {D B : ℝ},
      Room n → 16*n ≤ r → 0 ≤ D → Linear.Entries (inner n) U D →
      IsBoundedObservable X → DependsOn X (box (inner n) : Set Site) →
      Stress.Fixed.prediction X (inner n) ≤ B →
      Stress.Fixed.prediction (s.read n U * X) r ≤ C * D * B := by
  obtain ⟨H,hH,hp⟩ := pin Current.bounded_twist
  obtain ⟨L,hL,hl⟩ := Traction.smooth_bound s.P
  refine ⟨729*H^2*2048^3*9*(6*L),by positivity,?_⟩
  intro n r U X D B hr hw hD hu hx hs hb
  have hf := array_fee (T := Linear.strain n s.P) hr hD hu (by positivity : 0 ≤ 6*L)
    (fun _ => Stokes.strain_bound s.P _ (fun a b => hl a b 2 (by decide) _))
  have he := hf.marked (by positivity) hH hp hr hw
    (hr.annulus (band_outer n) (band_inner n)) hx hs hb
  rw [s.read_eq hr.index_pos] at he
  exact he.trans_eq (by ring)

theorem enlarge_prediction :
    ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ {r : ℕ} {X : Observable},
      16*n ≤ r → IsBoundedObservable X → DependsOn X (box (inner n) : Set Site) →
      prediction X r ≤ C * prediction X (inner n) := by
  obtain ⟨C,hC,hc⟩ := Linear.shift_price
  have ht : Tendsto inner atTop atTop := tendsto_nat_floor_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 1/256))
  refine ⟨C,hC,?_⟩
  filter_upwards [ht.eventually hc,room] with n h₁ hr r X hw hx hs
  have he := h₁ (by have := hr.inner_le; omega : 16*inner n ≤ r)
    (Displacement.origin_mem _) hx hs
  rwa [QFTInfra.LatticeMaximalCorrelation.shift_zero] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
