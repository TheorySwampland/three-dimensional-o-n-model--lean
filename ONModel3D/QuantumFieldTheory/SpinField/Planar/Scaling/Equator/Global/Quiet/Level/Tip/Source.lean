module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Rates
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Source.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Late
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import UniqueCFT.Conformal.WordVacuum

/-! Assemble the source estimates from the three advancing end rates.
The same tail estimate supplies integrability for the refinement
limit and turns the small pole into decay on every fixed mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip

open Critical Critical.Interaction Filter MeasureTheory NonGaussian StatisticalMechanics Set
open Loop (Weight patch)
open Loop.Time
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

def Prices {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : Ground H) (ξ : ℝ → H) (_ : ℝ → ℝ) (Δ : ℝ) : Prop :=
  ∃ B C q : ℝ, 0 ≤ C ∧ q ∈ Ioc (0:ℝ) 1 ∧ ∀ᶠ T in atTop, ∃ D, ∀ᶠ h in 𝓝[>] (0:ℝ),
    Rates (ξ T) (planeNet G.net) (T ^ (1/(3-Δ))) B C q D h

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2} {η : ℝ × ℝ → ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

theorem late_of_prices (hw : Weight η) (h : OnSource hν hS hp P Prices) :
    OnSource hν hS hp P (Late η) := by
  refine late_of_sweep hν hS hp hw ?_
  intro hP Δ hs hc t ht hl hz U hu W hW ρ hρ x X r ha G K hD hR
  have hr := turns hν hS hp hP Δ hs hc t ht hl hz U hu W hW ρ hρ x X r K hD hR
  obtain ⟨B,C,q,hC,hq,he⟩ := h hP Δ hs hc t ht hl hz U hu W hW ρ hρ x X r K hD hR
  let k := Rigid.Special.Axis.MagneticNet.Disk.source hν hS ha hl hz hu hW ht
    (fun n => Real.exp_neg (t n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hz hu hW ht fun n => Real.exp_neg (t n)
  exact swept_of_rates ⟨k.planar,k.circles⟩ hr (fun _ =>
    UniqueCFT.Entropy.PulseWord.Algebra.vacuum (Sphere.vector_norm ..)) hC hq he

theorem sourced_of_prices (hw : Weight η) (hη : tsupport η ⊆ patch) (hn : 0 ≤ η)
    (ha : OnSource hν hS hp P (Reads η) → OnSource hν hS hp P (Refined η))
    (hb : OnSource hν hS hp P Near) (hc : OnSource hν hS hp P (Strong.SmallPole η))
    (hd : OnSource hν hS hp P Prices) : Sourced hν hS hp P η := by
  have ht := late_of_prices hν hS hp hw hd
  have hi := Strong.pole_of_small hν hS hp hw hη hn hc
  have hr := reads_of_late hν hS hp hw hη hn hi ht
  exact sourced_of_late hν hS hp hw hη hn (ha hr) hb
    (Strong.strong_of_small hν hS hp hw hη hn hc ht) hi ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip
end
