module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Chart.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Source
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Chart.Normalize
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm

/-! Two changes of width O(h) over separated arcs of a disk have vacuum
charge o(h), uniformly in the radius on every interval bounded away from
zero. The base region may vary inside the two bands. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Chart

open Filter Metric Set
open Complex (I)
open UniqueCFT.Geometry.Pulse (above)
open scoped ComplexConjugate Topology

open Thin (slit Changes Straight)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Sweep (PlanarMap PlanarRigid)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge (conjugate conjugate_mul)
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {S T : Set Circle} {D A B P Q Z : Set ℂ}
    {x y a b c ε R L h : ℝ}

/-- The circular version of the two-band estimate. -/
def Circular (G : Ground H) : Prop :=
  ∀ {z : Circle} {r s L c ε : ℝ}, 0 ≤ r → r < s → s ≤ 2 → 0 < L → 0 < c → 0 < ε →
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ R ≥ L, ∀ P Q Z,
      Changes (ball 0 R) (fringe R (c*h) (closedBall z r)) (fringe R (c*h) (ball z s)ᶜ) P Q Z →
      chargeAt G.vacuum (planeNet G.net P) (planeNet G.net Q) (planeNet G.net Z) ≤
        ENNReal.ofReal (ε*h)

theorem circular (hG : Circles G) (hΩ : ‖G.vacuum‖ = 1) (p : Straight G)
    (hr : PlanarRigid G.vacuum (planeNet G.net))
    (hs : ∀ R : ℝ, 0 < R →
      PlanarMap G.vacuum (planeNet G.net) (planeNet G.net) (fun z => R • z)) : Circular G := by
  intro z r s L c ε h₀ h₁ h₂ hL hc hε
  obtain ⟨v,x,y,a,b,ha,hb,hxy,hv,hw⟩ := place h₀ h₁ h₂
  let u := z*v⁻¹
  have he (w : Circle) : dist (u*w) z = dist w v := by
    simpa only [show u*v = z by simp [u]] using dist_rotate u v w
  filter_upwards [on_unit hG hΩ p (isCompact_closedBall v r) isOpen_ball.isClosed_compl.isCompact
    hv hw ha hb hxy (div_pos hc hL) hε] with h ht
  intro R hR P Q Z d
  have hp := hL.trans_le hR
  have hq : Bornology.IsBounded Q := by
    refine ((isBounded_ball (x := (0:ℂ)) (r := R)).union ((fringe_bounded R (c*h) (closedBall z r)).union
      (fringe_bounded R (c*h) (ball z s)ᶜ))).subset ?_
    intro w hw
    by_cases h : w ∈ ball (0:ℂ) R
    · exact Or.inl h
    · exact Or.inr (d.extra ⟨hw,h⟩)
  have hz := (fringe_bounded _ _ _).subset d.probe
  obtain ⟨U,hU,hM⟩ := placePlane_map hp hr (hs R hp) u
  have hf := continuous_placePlane R u
  have hu := pull _ d (d.first.preimage hf) (d.second.preimage hf) (d.test.preimage hf)
  rw [placePlane_disk hp] at hu
  rw [← chargeAt_fixed U hΩ hU,← hM _ d.first (hq.subset d.mono),← hM _ d.second hq,
    ← hM _ d.test hz]
  exact ht _ _ _ (hu.enlarge
    (placePlane_fringe hL hR fun w hw => by rwa [mem_closedBall,he] at hw)
    (placePlane_fringe hL hR fun w hw => by rwa [mem_compl_iff,mem_ball,he] at hw))

open Critical Critical.Interaction MeasureTheory NonGaussian
open Equator.Loop.Time Rigid.Special.Axis

theorem physical {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp P (fun G _ _ _ => Circular G) := by
  intro hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  have hG := circles hν hS hp hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  let q := MagneticNet.Disk.source hν hS ha hl hn hu hW ht (fun n => Real.exp_neg (t n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hn hu hW ht fun n => Real.exp_neg (t n)
  intro z a b L c ε h₀ h₁ h₂ hL h₃ h₄
  exact circular hG q.unit (Thin.straight q hν (ht.mono_left hu) (Light.Plane.nested_le U hW))
    q.rigid (Dilation.physical_planar hν hS ha hl hn hu hW ht (fun n => Real.exp_neg (t n)) K hD hY)
    h₀ h₁ h₂ hL h₃ h₄

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Chart
