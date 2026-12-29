module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Vector
public import UniqueCFT.Entropy.FiniteChain.Score
import Mathlib.Tactic.Linarith

/-! The tables of the uniform spherical source on the physical net. A
latitude of the sphere is a circle of the plane whose radius is not one,
so the source is read at the length of the orbit. Four separate estimates
on these explicit tables give the source input for quiet windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Real Set StatisticalMechanics
open Loop (Weight Expansion latitude patch)
open Loop.Source (hemisphere strength)
open Loop.Time
open Physical (poleValue increment)
open Planar.Recovery.Plane (Realization exists_realization)
open Selection.Speed (spacing)
open Sphere (freeEnergy)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra (expect)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (relative)
open UniqueCFT.Entropy.Sector (Rays)
open UniqueCFT.Entropy.Sweep (magnify)
open UniqueCFT.Modular.Inclusion (Ground Kinematics)
open UniqueCFT.Modular.Sector (DiskLaw)
open Light.Plane (nested_le)
open scoped Topology

local notation "Ξ" => Planar.Recovery.Block.Coupling.Space

section Table

variable {J : ℝ → ℝ} {K : ℕ → ℕ → ℝ → ℝ} {η : ℝ × ℝ → ℝ} {U U' : ℝ → ℝ → ℝ}
    {V : ℝ → ℕ → ℝ} {f : ℝ}

/-- Caps with the same strong source constant are interchangeable. -/
theorem Table.change (h : Table J K η U V) (hw : Weight η) (hu : Expansion η U f)
    (hu' : Expansion η U' f) : Table J K η U' V := by
  obtain ⟨e,he,hx⟩ := h.excess
  refine ⟨⟨fun T => e T + ((∫ z, latitude η (U T) z) - ∫ z, latitude η (U' T) z),?_,?_⟩,
    h.strong,h.tail⟩
  · simpa only [sub_self, add_zero] using he.add ((hw.limit hu).sub (hw.limit hu'))
  filter_upwards [hx] with T hT
  convert hT using 2
  ring

end Table

/-- Radius of the circle carrying the disk centres of a latitude. The
source has density one plus a quarter of the squared radius to the power
of minus its codimension, so the unit hemisphere is the disk of radius two. -/
def orbit (z : ℝ × ℝ) : ℝ := 2 * sin z.1 / (cos z.2 + cos z.1)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The planar net read at a given length. -/
def placed (M : Set ℂ → VonNeumannAlgebra H) (s : ℝ) (A : Set ℂ) : VonNeumannAlgebra H :=
  M (magnify s A)

/-- The latitude table of a vector state on the mesh of index n. -/
def sourceTable (ξ : H) (M : Set ℂ → VonNeumannAlgebra H) (η : ℝ × ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ z, η z * Quiet.field (poleValue ξ (placed M (orbit z))) (increment ξ (placed M (orbit z)))
    n (Loop.Ratio.radius z)

/-- One-sided energy of the source on a cap minus its relative entropy. -/
def excess (G : Ground H) (ξ : ℝ → H) (F : ℝ → ℝ) (Δ T r : ℝ) : ℝ :=
  π * (1 - cos r)^2 / (2 * sin r) * (2 * Δ / (3*π) * (T * deriv F T)) -
    relative (planeNet G.net (Metric.ball 0 (2 * tan (r/2)))) (expect (ξ T)) (expect G.vacuum)

/-- On the hemisphere the relative entropy known from the free energy
turns the excess into the hemisphere energy. -/
theorem excess_half {G : Ground H} {ξ : ℝ → H} {F : ℝ → ℝ} {Δ T : ℝ}
    (h : relative (planeNet G.net (Metric.ball 0 2)) (expect (ξ T)) (expect G.vacuum) =
      T * deriv F T - F T) :
    excess G ξ F Δ T (π/2) = hemisphere (1/(3-Δ)) F T := by
  have hd : (2 : ℝ) * tan (π/2/2) = 2 := by
    rw [show π/2/2 = π/4 by ring, tan_pi_div_four, mul_one]
  rw [excess, hd, h, cos_pi_div_two, sin_pi_div_two, hemisphere]
  field_simp
  ring

/-- At a fixed source the refinement of the table converges to the caps. -/
def Refined (η : ℝ × ℝ → ℝ) (G : Ground H) (ξ : ℝ → H) (F : ℝ → ℝ) (Δ : ℝ) : Prop :=
  ∀ᶠ T in atTop, Tendsto (fun j : ℕ => sourceTable (ξ T) (planeNet G.net) η (2^j) -
    ∫ z, vacuum (poleValue G.vacuum (planeNet G.net)) (increment G.vacuum (planeNet G.net)) η (2^j) z)
      atTop (𝓝 (∫ z, latitude η (excess G ξ F Δ T) z))

/-- Every cap has the hemisphere energy at its own source strength. -/
def Near (G : Ground H) (ξ : ℝ → H) (F : ℝ → ℝ) (Δ : ℝ) : Prop :=
  ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ T in atTop,
    ContinuousOn (excess G ξ F Δ T) (Icc (2/5) (11/5)) ∧ ∀ r ∈ Icc (2/5 : ℝ) (11/5),
      |excess G ξ F Δ T r - hemisphere (1/(3-Δ)) F (strength (1/(3-Δ)) T r)| ≤ e T

/-- A strong source empties every fixed dyadic mesh. -/
def Strong (η : ℝ × ℝ → ℝ) (G : Ground H) (ξ : ℝ → H) (_ : ℝ → ℝ) (_ : ℝ) : Prop :=
  ∀ᶠ j : ℕ in atTop, Tendsto (fun T => sourceTable (ξ T) (planeNet G.net) η (2^j)) atTop (𝓝 0)

/-- The refinements below one mesh are small for all strong sources. -/
def Tail (η : ℝ × ℝ → ℝ) (G : Ground H) (ξ : ℝ → H) (_ : ℝ → ℝ) (_ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ T in atTop, ∀ᶠ i : ℕ in atTop,
    |sourceTable (ξ T) (planeNet G.net) η (2^j) - sourceTable (ξ T) (planeNet G.net) η (2^i)| ≤ ε

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {P : FieldLaw 2} {η : ℝ × ℝ → ℝ}

/-- A property of the spherical source on every physical grid of a
conformal law. The free energy and the dimension are those of the law. -/
def OnSource (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (P : FieldLaw 2)
    (A : ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      Ground H → (ℝ → H) → (ℝ → ℝ) → ℝ → Prop) : Prop :=
  ∀ (hP : P ∈ clusterLaws ν S p) (Δ : ℝ) (hs : Scales P Δ), Conformal (Magnetic.kernel P) Δ →
    ∀ (t : ℕ → ℝ) (ht : Tendsto t atTop atTop)
      (hl : Tendsto (law ν S (probeUnit ν S p) ∘ spacing ∘ t) atTop (𝓝 P))
      (hn : P.toMeasure ≠ Measure.dirac (0 : Field 2))
      (U : Ultrafilter ℕ) (hu : (U : Filter ℕ) ≤ atTop)
      (W : Ultrafilter (ℕ × ℕ)) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
      (ρ : Measure Ξ) (_ : IsProbabilityMeasure ρ) (x : ℕ → Ξ → SpinConfiguration 2) (X : Ξ → Field 2)
      (r : Realization ρ ν.toMeasure P x X
        fun n => Recovery.Strong.Mesh.field S (probeUnit ν S p) ((spacing ∘ t) n)),
      let ha : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
      let G := Recovery.Plane.Physical.ground (a := spacing ∘ t) hν hS ha hl hn hu hW ht
        fun n => Real.exp_neg (t n)
      Kinematics G → DiskLaw G → Rays G →
        A G (Sphere.vector r hν hS hp ha hl hs hu (nested_le U hW) ht fun n => Real.exp_neg (t n))
          (freeEnergy hν hS hp hP hs) Δ

/-- The four estimates supply the source tables of a conformal law. -/
theorem sourced (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Weight η) (hη : tsupport η ⊆ patch)
    (h₁ : OnSource hν hS hp P (Refined η)) (h₂ : OnSource hν hS hp P Near)
    (h₃ : OnSource hν hS hp P (Strong η)) (h₄ : OnSource hν hS hp P (Tail η)) :
    Sourced hν hS hp P η := by
  intro hP Δ hs hc t ht hl hn U hu W hW G K hD hR
  have ha : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  obtain ⟨ρ,hρ,x,X,r⟩ := exists_realization hS hl
  have h₁ := h₁ hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r K hD hR
  obtain ⟨e,he,h₂⟩ := h₂ hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r K hD hR
  have h₃ := h₃ hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r K hD hR
  have h₄ := h₄ hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r K hD hR
  have hd : 0 < 3-Δ := by linarith only [(Sphere.calibrate hν hS hp hP hs).1.2]
  obtain ⟨a,b,A,f,hA,_,hf,hx⟩ := Sphere.Barrier.finite_part hν hS hp hP hs hc
  have hy := (expansion hν hS hp hP hs hc).2 hw hη
  rw [Part.eq hν hS hp ⟨hP,Δ,hs,hc,hf⟩] at hy
  have hz := Loop.Source.cap (one_div_pos.mpr hd)
    (show 0 ≤ 4/3*(2*π^2*(3-Δ)*A) by positivity) hx he h₂ hw hη
  refine ⟨_,Table.change (U := fun T => excess G _ (freeEnergy hν hS hp hP hs) Δ T)
    ⟨⟨0,tendsto_const_nhds,?_⟩,h₃,h₄⟩ hw hz hy⟩
  filter_upwards [h₁] with T hT
  rw [Pi.zero_apply, add_zero]
  exact hT

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
end
