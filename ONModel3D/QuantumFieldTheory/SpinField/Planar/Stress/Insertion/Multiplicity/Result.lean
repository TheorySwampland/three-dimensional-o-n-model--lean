module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Primary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Leading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Orthogonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume.Result

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! Absence of rigid charges for a neutral primary orthogonal to
the reference tensor. The first magnetic coefficient vanishes on
three-point functions, and the spectral gap makes the remaining
contribution negligible on a small sphere. -/

open NonGaussian Scaling Fixed
open WardFlux WardFlux.Single
open Stress.Visible.Spin
open QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {U : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {W J : Family (Primary (magneticExtension K) Δ 3)}

theorem leading_of_three_zero (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ) (ht : Current.BoundedTwist)
    (hs : Fusion.Odd.Simple K Δ)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hb : BoundedOrbit (magneticExtension K) Δ)
    (hn : ∀ a b, Neutral (J a b).val)
    (hp : (active (magneticExtension K) Δ (values J)).IsPrimary (fun _ => Δ))
    (h₃ : ThreeVanishing (active (magneticExtension K) Δ (values J))) :
    Leading (active (magneticExtension K) Δ (values J)) (fun _ _ _ => 0) Δ := by
  have hf := Fixed.Construction.Visible.Volume.finite hν hS h ht 3
  obtain ⟨R⟩ := representation hν hS h J
  have he := exterior_limit hc hb (one_half_pos.trans h.lower).le (by linarith [h.upper])
    hf hs hn hp (active_scaledBound hν hS h hn) h₃ R
  exact he.leading hp (active_recentered hc hb J)

theorem rigid_zero (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ) (ht : Current.BoundedTwist)
    (hs : Fusion.Odd.Simple K Δ)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hb : BoundedOrbit (magneticExtension K) Δ)
    (hW : Covariant (angles hc hb 3) W) (hw : values W = tensor K Δ B)
    (hJ : Covariant (angles hc hb 3) J) (ho : Orthogonal J W)
    (hn : ∀ a b, Neutral (J a b).val) (hB : B ≠ 0) :
    RigidZero (magneticExtension K) Δ (values J) := by
  have hp := active_primary hc hb hJ hn
  have hl := leading_of_three_zero hν hS h ht hs hc hb hn hp
    (three_zero hν hS h hc hb hW hw hJ ho hn hB hp)
  intro n
  exact rigid_of_law hc hb J (active_localLaw hν hS h hJ hn hp hl)

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
