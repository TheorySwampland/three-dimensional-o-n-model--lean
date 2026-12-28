module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Recenter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Bound

/-! A neutral primary with zero leading magnetic coefficient has zero
local conformal charges, including simultaneous charges at several slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace WardFlux.Single

open QFTInfra.CFT Stress.Geometry
open Critical.Interaction hiding radius
open Shear.Single (ordered ordered_spin splitting)
open Scaling NonGaussian Insertion.Wick QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
  {n j k : ℕ} {u x : Point 2} {y : Config 2 n} {A : Tensor}

open Insertion.Radial
open Stress.Visible.Spin (Family)

theorem active_localLaw (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    {T : Family (Primary (magneticExtension K) Δ 3)}
    (hT : Stress.Visible.Spin.Covariant (angles (magneticExtension_conformal hν hS h)
      (boundedOrbit hν hS h (fun m l w _ => congrFun (magneticExtension_spin K m l) w)
        (magneticExtension_conformal hν hS h)) 3) T)
    (hn : ∀ a b, Mirror.Neutral (T a b).val)
    (hp : (Mirror.active (magneticExtension K) Δ (Mirror.values T)).IsPrimary (fun _ => Δ))
    (hl : Leading (Mirror.active (magneticExtension K) Δ (Mirror.values T)) (fun _ _ _ => 0) Δ) :
    LocalLaw (Mirror.active (magneticExtension K) Δ (Mirror.values T)) (fun _ _ _ => 0) Δ := by
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h (fun m l w _ => congrFun (magneticExtension_spin K m l) w) hc
  have hg := Mirror.active_fields hc hb hT
  obtain ⟨R⟩ := Mirror.representation hν hS h T
  intro _ l _ _ _ _ hy
  exact R.local_zero hg hp (active_recentered hc hb T) hc hb (by linarith [h.upper]) hl
    (active_scaledBound hν hS h hn) l hy

end WardFlux.Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
