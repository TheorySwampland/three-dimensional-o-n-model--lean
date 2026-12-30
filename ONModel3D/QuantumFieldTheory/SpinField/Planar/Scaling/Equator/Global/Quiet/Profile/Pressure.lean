module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Spread
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Pressure
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Mirror
import Mathlib.Tactic.Linarith

/-! The pressure comparison on an annulus holds at every large lattice
width whose rescaled law lies in one fixed neighbourhood of a compact
set of conformal clusters. The field ceiling is common to all of them. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

open Critical NonGaussian MeasureTheory Filter Set
open StatisticalMechanics StatisticalMechanics.LayerBridge
open Stress.Fixed Stress.Fixed.Gap Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.Response (mesh)
open Rigid.Special (primaryLaws)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {F : Set (FieldLaw 2)} {ε K L : ℝ} {R : ℕ}

/-- One annulus of width R carries a positive field below the ceiling K
that makes its two sides almost independent under hard pins. -/
@[expose] def Good (ν : ProbabilityMeasure (SpinConfiguration 2)) (ε K : ℝ) (R : ℕ) : Prop :=
  ∃ w : Site → ℝ, Pressure.Profile ν K R w ∧ ∀ o : ↥(Pressure.volume R),
    Pressure.Aligned (Pressure.source o w) (region (Pressure.volume R) (Pressure.inner R))
      (region (Pressure.volume R) (Pressure.seam R)) (1+ε)

theorem Good.mono (hK : K ≤ L) (h : Good ν ε K R) : Good ν ε L R := by
  obtain ⟨w,hw,ha⟩ := h
  exact ⟨w,⟨hw.1,hw.2.1,fun x => (hw.2.2 x).trans
    (div_le_div_of_nonneg_right hK (Real.sqrt_nonneg _))⟩,ha⟩

/-- A common ceiling, a common neighbourhood and a common first width. -/
theorem pressure (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hF : F ⊆ primaryLaws ν S p) (hc : IsCompact F) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∃ O : Set (FieldLaw 2), IsOpen O ∧ F ⊆ O ∧ ∃ R₀ : ℕ, ∀ R ≥ R₀,
      law ν S (probeUnit ν S p) (mesh R) ∈ O → Good ν ε K R := by
  refine spread (G := Good ν ε) hν hS hp Good.mono hc fun P hP u hr => ?_
  obtain ⟨_,Δ,hs,hq⟩ := hF hP
  obtain ⟨K,_,he⟩ := (Sphere.Barrier.reflected hν hS hp hr hs hq).pressure hν ε hε
  exact ⟨K,(Sphere.Barrier.tends_level hr.strict.tendsto_atTop).eventually he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
