module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Turn.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import UniqueCFT.Conformal.WordVacuum
import Mathlib.Tactic.Linarith

/-! The uniform tail follows from smallness of a single charge per
unit angle on arbitrarily fine meshes at each large source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Real Set StatisticalMechanics
open Loop (Weight patch)
open Loop.Ratio (radius)
open Loop.Time
open Physical (poleValue)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra (Vacuum)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {η : ℝ × ℝ → ℝ} {F : ℝ → ℝ} {Δ : ℝ}

def Pole (η : ℝ × ℝ → ℝ) (G : Ground H) (ξ : ℝ → H) (_ : ℝ → ℝ) (_ : ℝ) : Prop :=
  ∀ᶠ T in atTop, Integrable fun z => η z * poleValue (ξ T) (placed (planeNet G.net) (orbit z)) (radius z)

def Late (η : ℝ × ℝ → ℝ) (G : Ground H) (ξ : ℝ → H) (_ : ℝ → ℝ) (_ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, ∃ᶠ i : ℕ in atTop, Priced (ξ T) (planeNet G.net) η (2^i) ε

theorem Late.tail [TopologicalSpace.SeparableSpace H]
    (hl : Late η G ξ F Δ) (hp : Pole η G ξ F Δ) (hM : Seamless (planeNet G.net))
    (hv : ∀ T, Vacuum (ξ T)) (hr : Turns G ξ F Δ)
    (hw : Weight η) (hη : tsupport η ⊆ patch) (hn : 0 ≤ η) : Tail η G ξ F Δ := by
  intro ε hε
  refine .of_forall fun j => ?_
  unfold Pole at hp
  filter_upwards [hp,hl (ε/(2*π)) (by positivity)] with T hT h
  refine .of_forall fun i => ?_
  obtain ⟨k,hk,hk'⟩ := (h.and_eventually (eventually_ge_atTop (max j i))).exists
  have ha := hk.distance (hv T) hM (hr T) hw hη hn hT ((le_max_left _ _).trans hk')
  have hb := hk.distance (hv T) hM (hr T) hw hη hn hT ((le_max_right _ _).trans hk')
  rw [mul_div_cancel₀ _ (by positivity : 2 * π ≠ 0)] at ha hb
  exact abs_le.mpr ⟨by linarith only [ha.2,hb.1],by linarith only [ha.1,hb.2]⟩

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {P : FieldLaw 2}

theorem tail_of_late (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Weight η) (hη : tsupport η ⊆ patch) (hn : 0 ≤ η)
    (hb : OnSource hν hS hp P (Pole η)) (he : OnSource hν hS hp P (Late η)) :
    OnSource hν hS hp P (Tail η) := by
  intro hP Δ hs hc t ht hl hz U hu W hW ρ hρ x X r ha G K hD hR
  have hr := turns hν hS hp hP Δ hs hc t ht hl hz U hu W hW ρ hρ x X r K hD hR
  have hb := hb hP Δ hs hc t ht hl hz U hu W hW ρ hρ x X r K hD hR
  have he := he hP Δ hs hc t ht hl hz U hu W hW ρ hρ x X r K hD hR
  let q := Rigid.Special.Axis.MagneticNet.Disk.source hν hS ha hl hz hu hW ht
    (fun n => Real.exp_neg (t n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hz hu hW ht fun n => Real.exp_neg (t n)
  exact he.tail hb ⟨q.planar,q.circles⟩ (fun _ =>
    UniqueCFT.Entropy.PulseWord.Algebra.vacuum (Sphere.vector_norm ..)) hr hw hη hn

theorem sourced_of_late (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Weight η) (hη : tsupport η ⊆ patch) (hn : 0 ≤ η)
    (h₁ : OnSource hν hS hp P (Refined η)) (h₂ : OnSource hν hS hp P Near)
    (h₃ : OnSource hν hS hp P (Strong η)) (hb : OnSource hν hS hp P (Pole η))
    (he : OnSource hν hS hp P (Late η)) : Sourced hν hS hp P η :=
  sourced hν hS hp hw hη h₁ h₂ h₃ (tail_of_late hν hS hp hw hη hn hb he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip
end
