module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Residual.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Dyadic.Result
import Mathlib.Tactic.Positivity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Result

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Dyadic.Price
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Ultra.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Dyadic.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Rim.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Actual
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Physical.Split

/-! Apply both local and fixed-disk preparations to the same
physical net at each placement of the spherical table. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Residual

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set Strong Metric
open scoped Pointwise
open Loop.Time Rigid.Special.Axis
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {τ : ℕ → ℝ} {V : Filter Light.Index}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2}

def Model (G : Ground H) (ξ : ℝ → H) : Prop :=
  ∀ᶠ T in atTop, ∀ t : ℝ, 0 < t → ∃ C B q, 0 ≤ C ∧ 0 ≤ B ∧ 1 < q ∧ q ≤ 2 ∧
    Decay.Exterior (placed (planeNet G.net) t) G.vacuum (ξ T) C B q

theorem assemble [TopologicalSpace.SeparableSpace H] {ξ : ℝ → H} {Δ : ℝ}
    (m : Seamless (planeNet G.net)) (hΩ : ‖G.vacuum‖ = 1) (hξ : ∀ T, ‖ξ T‖ = 1)
    (hg : Corner.Circles G) (hw : Read.Dyadic.Regional G) (hh : Model G ξ)
    (hp' : ∀ T : ℝ, 1 ≤ T → ∀ R : ℝ, 0 < R →
      Prepares (planeNet G.net (ball 0 R)) G.vacuum (ξ T) (diskCost Δ R * T^4)) :
    Dyadic.Decays G ξ := by
  filter_upwards [hh,eventually_ge_atTop 1] with T hT ht' z hz
  have hs' := orbit_pos hz
  obtain ⟨C,B,u,hC,hB,hu,hu',hv⟩ := hT _ hs'
  have hf := hp' T ht' (orbit z*10) (by positivity)
  have hi : Table.net G z (ball 0 10) = planeNet G.net (ball 0 (orbit z*10)) := by
    change planeNet G.net (orbit z • ball 0 10) = _
    rw [smul_ball hs'.ne',Real.norm_of_nonneg hs'.le,smul_zero]
  rw [← hi] at hf
  have hb : 0 ≤ diskCost Δ (orbit z*10)*T^4 := mul_nonneg (diskCost_pos ..).le (by positivity)
  exact Decay.decay (m.placed hs') ((Read.Dyadic.detects m hg hw).placed hs') hΩ hv
    (residual (m.placed hs') hΩ (hξ T)
      (fun _ h => budget m hg hw hs' h) hf hb hC hu) hB hC hu hu'

theorem actual (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp P (fun G ξ _ _ => Model G ξ) →
    OnSource hν hS hp P (fun G ξ _ _ => Dyadic.Decays G ξ) := by
  intro h hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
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
  have hh := h hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hp' := prepares_source hν hS hp hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  exact assemble (Δ := Δ) m q.unit (fun _ => Sphere.vector_norm ..) hg hw hh hp'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Residual
