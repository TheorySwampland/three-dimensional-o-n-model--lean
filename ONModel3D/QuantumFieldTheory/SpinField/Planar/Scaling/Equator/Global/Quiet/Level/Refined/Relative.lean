module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Source
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The full relative entropy contribution of the actual spherical
source. Only the one-sided energy part remains in the refinement
identity after adding back the measured relative entropies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Real Set
open Loop (latitude patch Weight)
open Loop.Time
open Physical (poleValue increment)
open Corner (Polar disk)
open Latitude (relativeTable relative_limit latitude_disk)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {F : ℝ → ℝ} {Δ T : ℝ}
    {η : ℝ × ℝ → ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {P : FieldLaw 2}

theorem actual_relative (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Weight η) (hη : tsupport η ⊆ patch) :
    OnSource hν hS hp P (fun G ξ _ _ => ∀ T : ℝ, 1 ≤ T →
      Integrable (latitude η (disk G (ξ T))) ∧
      Tendsto (fun j : ℕ => relativeTable G (ξ T) η (2^j))
        atTop (𝓝 (∫ z, latitude η (disk G (ξ T)) z))) := by
  intro hP Δ hs hc t ht hl hz U hu W hW ρ hρ x X r ha G K hD hY T hT
  have hg := Disk.rotations hν hS hp hP Δ hs hc t ht hl hz U hu W hW ρ hρ x X r K hD hY
  have hv := Corner.polar_source hν hS hp (Disk.rotations hν hS hp) (prepared hν hS hp)
    hP Δ hs hc t ht hl hz U hu W hW ρ hρ x X r K hD hY T hT
  let q := Rigid.Special.Axis.MagneticNet.Disk.source hν hS ha hl hz hu hW ht
    (fun n => Real.exp_neg (t n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hz hu hW ht fun n => Real.exp_neg (t n)
  exact ⟨(latitude_disk hv hw hη).1,relative_limit hv hg ⟨q.planar,q.circles⟩ hw hη⟩

def capEnergy (F : ℝ → ℝ) (Δ T r : ℝ) : ℝ :=
  π * (1 - cos r)^2 / (2 * sin r) * (2 * Δ / (3*π) * (T * deriv F T))

theorem continuous_capEnergy (F : ℝ → ℝ) (Δ T : ℝ) :
    ContinuousOn (capEnergy F Δ T) (Icc (2/5) (11/5)) := by
  have hn (r : ℝ) (hr : r ∈ Icc (2/5) (11/5)) : 2*sin r ≠ 0 :=
    mul_ne_zero two_ne_zero (sin_pos_of_pos_of_lt_pi (by linarith only [hr.1])
      (by linarith only [hr.2,pi_gt_three])).ne'
  exact ((continuous_const.mul ((continuous_const.sub continuous_cos).pow 2)).continuousOn.div
    (continuous_const.mul continuous_sin).continuousOn hn).mul continuousOn_const

theorem latitude_excess (hw : Weight η) (hs : tsupport η ⊆ patch)
    (hi : Integrable (latitude η (disk G (ξ T)))) :
    (∫ z, latitude η (excess G ξ F Δ T) z) =
      (∫ z, latitude η (capEnergy F Δ T) z) - ∫ z, latitude η (disk G (ξ T)) z := by
  rw [← integral_sub (hw.integrable_latitude hs (continuous_capEnergy F Δ T)) hi]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have he (r : ℝ) : excess G ξ F Δ T r = capEnergy F Δ T r - disk G (ξ T) r := rfl
  simp only [latitude,he]
  ring

/-- Add the relative entropy of each cap and the relative correction
of the short tubes to the measured table difference. -/
def energyTable (G : Ground H) (x : H) (η : ℝ × ℝ → ℝ) (n : ℕ) : ℝ :=
  (sourceTable x (planeNet G.net) η n -
    ∫ z, vacuum (poleValue G.vacuum (planeNet G.net)) (increment G.vacuum (planeNet G.net)) η n z) +
    relativeTable G x η n

theorem through_energy (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Weight η) (hη : tsupport η ⊆ patch)
    (he : OnSource hν hS hp P (fun G ξ F Δ => ∀ᶠ T in atTop,
      Tendsto (fun j : ℕ => energyTable G (ξ T) η (2^j)) atTop
        (𝓝 (∫ z, latitude η (capEnergy F Δ T) z)))) :
    OnSource hν hS hp P (Refined η) := by
  intro hP Δ hs hc t ht hl hz U hu W hW ρ hρ x X r ha G K hD hY
  have hv := actual_relative hν hS hp hw hη hP Δ hs hc t ht hl hz U hu W hW ρ hρ x X r K hD hY
  have hu' := he hP Δ hs hc t ht hl hz U hu W hW ρ hρ x X r K hD hY
  filter_upwards [hu',eventually_ge_atTop 1] with T ht hT
  rw [latitude_excess hw hη (hv T hT).1]
  exact (ht.sub (hv T hT).2).congr fun _ => add_sub_cancel_right ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined
