module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Late
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Magnetic

/-! The magnetic multipliers of a realizing grid are already maximal
abelian. Separating frames for this one algebra are therefore the whole
input of the quiet argument. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian StatisticalMechanics
open Loop.Time
open Light.Plane (nested_le origin localNet realize)
open Light.Symmetry (Frames)
open Planar.Recovery.Plane (Realization exists_realization)
open Planar.Recovery.Plane.Embedding (j)
open Planar.Recovery.Plane.Arm (Diagonal.net)
open Planar.Recovery.Strong.Mesh (field)
open Selection.Speed (spacing)
open scoped Topology

local notation "Ξ" => Planar.Recovery.Block.Coupling.Space

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}

/-- Separating frames of the diagonal magnetic algebra on every grid
realizing the given law. -/
def Separated (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (p : RealTest)
    (Q : FieldLaw 2) : Prop :=
  ∀ (t : ℕ → ℝ) (ht : Tendsto t atTop atTop)
    (hl : Tendsto (law ν S (probeUnit ν S p) ∘ spacing ∘ t) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (ρ : Measure Ξ) (_ : IsProbabilityMeasure ρ) (π : ℕ → Ξ → SpinConfiguration 2)
    (X : Ξ → Field 2)
    (r : Realization ρ ν.toMeasure Q π X fun n => field S (probeUnit ν S p) (spacing (t n)))
    (U : Ultrafilter ℕ) (hu : (U : Filter ℕ) ≤ atTop)
    (W : Ultrafilter (ℕ × ℕ)) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop),
    Frames (origin hν (nested_le U hW) (ht.mono_left hu))
      (localNet hν (nested_le U hW) (ht.mono_left hu))
      (j r hν hS (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht) hl hn hu (nested_le U hW) ht
        fun n => Real.exp_neg (t n))
      (Diagonal.net (realize hν (nested_le U hW) (ht.mono_left hu))
        (localNet hν (nested_le U hW) (ht.mono_left hu))
        (j r hν hS (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht) hl hn hu (nested_le U hW) ht
          fun n => Real.exp_neg (t n)))

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

theorem Separated.framed {Q : FieldLaw 2} (h : Separated hν hS p Q) : Framed hν hS p Q := by
  intro t ht hl hn
  have : ((atTop : Filter ℕ).curry (atTop : Filter ℕ)).NeBot := by
    refine ⟨fun h₀ => ?_⟩
    have hf : ∀ᶠ _ in (atTop : Filter ℕ).curry (atTop : Filter ℕ), False := by rw [h₀]; trivial
    exact (eventually_curry_iff.mp hf).exists.choose_spec.exists.choose_spec
  obtain ⟨ρ,hρ,π,X,r⟩ := exists_realization hS hl
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let W := Ultrafilter.of ((atTop : Filter ℕ).curry (atTop : Filter ℕ))
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop := Ultrafilter.of_le _
  exact ⟨ρ,hρ,π,X,r,U,hu,W,hW,_,
    Planar.Recovery.Plane.Arm.Magnetic.magnetic r hν hS
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht) hl hn hu hW ht fun n => Real.exp_neg (t n),
    h t ht hl hn ρ hρ π X r U hu W hW⟩

include hν hS hp in
/-- Separating frames alone give an inversion patch of the critical field. -/
theorem patch_of_separated (h : ∀ Q ∈ clusterLaws ν S p, Separated hν hS p Q) :
    ConformalFieldTheory.HasPatch ν S :=
  patch_of_frames hν hS hp fun Q hQ => (h Q hQ).framed hν hS

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
