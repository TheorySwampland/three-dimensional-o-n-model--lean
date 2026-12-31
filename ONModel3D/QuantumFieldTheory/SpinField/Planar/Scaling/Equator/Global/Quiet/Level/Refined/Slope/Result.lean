module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Slope.Secant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Source
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm

/-! Physical endpoint estimates imply the weighted slopes for
the common auxiliary table. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slope

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set
open Loop (Weight patch)
open Loop.Time

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {P : FieldLaw 2} {η : ℝ × ℝ → ℝ} {Y : ℝ × ℝ → Set (Set ℂ)}

theorem physical (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Weight η) (hs : tsupport η ⊆ patch)
    (h : OnSource hν hS hp P (fun G ξ F Δ => ∀ᶠ T in atTop, ∀ t,
      Terminal.Adapted G (ξ T) t Y →
        Listed t ∧ Terminal.Arc (Slice.entropy G (ξ T) t) t ∧
        Bow.Fan.Schedule (Slice.entropy G (ξ T) t) (excess G ξ F Δ T))) :
    OnSource hν hS hp P (Terminal.Slopes η Y) := by
  intro hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  let q := Rigid.Special.Axis.MagneticNet.Disk.source hν hS ha hl hn hu hW ht
    (fun n => Real.exp_neg (τ n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hn hu hW ht fun n => Real.exp_neg (τ n)
  have hg := Disk.rotations hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hv := Corner.polar_source hν hS hp (Disk.rotations hν hS hp) (prepared hν hS hp)
    hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hh := h hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  filter_upwards [hh,eventually_ge_atTop 1] with T hm hT t ht'
  obtain ⟨hl,ha,hb⟩ := hm t ht'
  exact secant hw hs (hv T hT) hg ⟨q.planar,q.circles⟩ hl ha hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slope
