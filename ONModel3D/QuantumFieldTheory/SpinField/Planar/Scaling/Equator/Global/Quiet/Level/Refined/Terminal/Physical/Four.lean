module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Removal.Result
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Residual.Source
import Mathlib.Tactic.Positivity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Result
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Ultra.Source
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Actual
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Physical.Split

/-! Apply the exterior preparation once at a radius covering the entire compact range of placements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Witness

open Refined.Residual
open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set Strong Metric
open scoped Pointwise
open Loop.Time Rigid.Special.Axis
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {τ : ℕ → ℝ} {V : Filter Light.Index}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2}

theorem assemble [TopologicalSpace.SeparableSpace H] {ξ : ℝ → H} {Δ : ℝ}
    (m : Seamless (planeNet G.net)) (hΩ : ‖G.vacuum‖ = 1) (hξ : ∀ T, ‖ξ T‖ = 1)
    (hg : Corner.Circles G) (hw : Read.Dyadic.Regional G) (hh : Model G ξ)
    (hp' : ∀ T : ℝ, 1 ≤ T → ∀ R : ℝ, 0 < R →
      Prepares (planeNet G.net (ball 0 R)) G.vacuum (ξ T) (diskCost Δ R * T^4)) :
    ∀ᶠ T in atTop, Uniform G (ξ T) := by
  filter_upwards [hh,eventually_ge_atTop 1] with T hT ht'
  have hs' : (0:ℝ) < 4 := by norm_num
  obtain ⟨C,B,u,hC,hB,hu,hu',hv⟩ := hT _ hs'
  have hf := hp' T ht' ((4:ℝ)*10) (by positivity)
  have hi : placed (planeNet G.net) 4 (ball 0 10) = planeNet G.net (ball 0 ((4:ℝ)*10)) := by
    change planeNet G.net ((4:ℝ) • ball 0 10) = _
    rw [smul_ball hs'.ne',Real.norm_of_nonneg hs'.le,smul_zero]
  rw [← hi] at hf
  have hb : 0 ≤ diskCost Δ ((4:ℝ)*10)*T^4 := mul_nonneg (diskCost_pos ..).le (by positivity)
  apply Terminal.uniform
  exact Decay.decay (m.placed hs') ((Read.Dyadic.detects m hg hw).placed hs') hΩ hv
    (residual (m.placed hs') hΩ (hξ T)
      (fun _ h => budget m hg hw hs' h) hf hb hC hu) hB hC hu hu'

theorem four (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp P (fun G ξ _ _ => ∀ᶠ T in atTop, Uniform G (ξ T)) := by
  intro hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  have hg := Corner.circles hν hS hp hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hr := Refined.Rim.actual hν hS hp hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  have he := Read.Lift.measured hν hS hp hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  let q := MagneticNet.Disk.source hν hS ha hl hn hu hW ht (fun n => Real.exp_neg (t n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hn hu hW ht fun n => Real.exp_neg (t n)
  change Read.Lift.Tested G.vacuum (planeNet G.net) at he
  let m : Seamless (planeNet G.net) := ⟨q.planar,q.circles⟩
  have hw := Read.Dyadic.regional q hg (Read.Price.dual_empty m (by
    have grid := Trace.actual_grid hν hS ha hl hn hu hW ht fun n => Real.exp_neg (t n)
    have hj : planeNet G.net univ =
        Light.Plane.localNet hν (Light.Plane.nested_le U hW) (ht.mono_left hu) univ :=
      grid.plane isOpen_univ
    rw [hj]
    exact Recovery.Plane.Physical.irreducible hν hS ha hl hn hu hW ht fun n => Real.exp_neg (t n))) he hr
  have hh := Removal.model hν hS hp hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hp' := prepares_source hν hS hp hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  exact assemble (Δ := Δ) m q.unit (fun _ => Sphere.vector_norm ..) hg hw hh hp'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Witness
end
