module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Shift.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Surface
import Mathlib.Tactic.FinCases

/-! The disk reflection property on a grid written with its own
spacing. Each of the two lattice tangents is a difference of the
corresponding rotated null rays. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular

open QFTInfra.Foundation Critical Critical.Interaction NonGaussian MeasureTheory Filter
open Planar.Recovery.Plane (Realization)
open Equator.Quiet.Level.Corner (Circles circles)
open Planar.Recovery.Plane.Physical (ground)
open Selection.Speed (spacing)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {u : Ultrafilter ℕ} {t : ℕ → ℝ} {a : ℕ → Spacing}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {Z : Ξ → Field 2}
    {W : Ultrafilter (ℕ × ℕ)}

set_option maxHeartbeats 1200000 in
theorem grid_circles
    (c : Realization ρ ν.toMeasure Q π Z
      (fun i => Planar.Recovery.Strong.Mesh.field F (probeUnit ν F p) (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hF : IsRawField F) (hp : p ≠ 0)
    (ha : Vanishing a)
    (hl : Tendsto (fun i => Scaling.law ν F (probeUnit ν F p) (a i)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (u : Filter ℕ) ≤ atTop) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    (d : Thermal.Dose.Transport.Physical.Mesh.Surface c hν hF ha hl hn hu hW ht he)
    (hQ : Q ∈ clusterLaws ν F p) {Δ : ℝ} (hs : Scales Q Δ)
    (hc : Conformal (Equator.Magnetic.kernel Q) Δ) :
    Circles (ground hν hF ha hl hn hu hW ht he) := by
  have heq : a = spacing ∘ t := funext fun i => Subtype.ext ((he i).trans (Real.exp_neg (t i)).symm)
  subst a
  obtain ⟨μ,hμ,w,Y,r⟩ := Planar.Recovery.Plane.exists_realization hF hl
  exact circles hν hF hp hQ Δ hs hc t ht hl hn u hu W hW μ hμ w Y r
    d.kinematics d.disks d.rays

open UniqueCFT.Geometry.Pulse (plane)
open UniqueCFT.Cap (rotate)
open WallFilter.Cone (plusRay minusRay turned_sub)
open WallFilter.Shift (tangent)

theorem coordinates {k : Fin 3} (hk : k ≠ 2) :
    ∃ θ : ℝ, UniqueCFT.Cap.rotate θ plusRay - UniqueCFT.Cap.rotate θ minusRay = plane (tangent k) := by
  fin_cases k
  · exact ⟨0,by rw [turned_sub,Real.sin_zero,Real.cos_zero]; rfl⟩
  · exact ⟨Real.pi/2,by rw [turned_sub,Real.sin_pi_div_two,Real.cos_pi_div_two]; rfl⟩
  exact (hk rfl).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular
end
