module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Elevation.Exterior

/-! A single height bound works for every admissible atom and for both wall laws, before choosing the alphabet or the detector width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Elevation

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Gap.Report (Test)
open WallGate.Door (predict)
open Replace (relocate)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

open Reference Recovery.Letter
open Network
open Network.Flow.Mark (Book)
open Layout (point siteAt)
open Magnetic.Word.Geometry (Allowed scene)
open Block (width)
open Equator.Window.Ramp.Budget.Plan.Scale (Growth)

variable {ν : ProbabilityMeasure Ω} {hν : IsFreeBoundaryState betaChi ν}
    {ρ : Spacing} {D : ℝ}

set_option maxHeartbeats 1200000 in
theorem bound (hD : 1 ≤ D) (hU : Uniform hν ρ D) : HeightBound hν ρ D := by
  intro A _ _ _ m L g N j l s k n κ F book t K P R T r δ ζ ε C₀ D' η B X _ _ U hb x h hs he f
  have leg (u : Cut.Atom (Contact.form t)) (hu : Allowed u) :
      (∀ o, |f u o| ≤ D) ∧ ∀ e : Entry.support K (Layout.sensor m N ρ j (point book t j u)) ⊆
        box (Survey.extentBox m j),
        Replace.Leg ν (Replace.source hν R book T l t u)
          ((Entry.sample K _ e).shifted P (siteAt R T l t u) (f u))
          (Layout.largeWall ρ book T t u) D η := by
    obtain ⟨ξ,hξ,ht⟩ := h.estimate u hu
    obtain ⟨hz,_,_,h₁,h₂,_,hw,hp⟩ := h.physical u hu
    have hq := Target.ratio_error h.context.short hξ ht h.mesh
    rw [← h.ratio,← Layout.point_size book j hu] at hq
    have hy := Layout.satellite h.ratio h.mesh hu hξ ht ρ book
    obtain ⟨ha,G,hG,hb'⟩ := observation hν hD hU P h.context.interior h.context.sensor_le
      (h.context.schedule.leg u hu) hy hq hw hz
    have hf : ∀ o, |f u o| ≤ D := by
      unfold f
      rw [Adjust.value_eq hz u]
      exact ha
    refine ⟨hf,fun e => ?_⟩
    exact Replace.from_axis (v := f u) hu h.ratio h.mesh hξ ht h.context e hG hf h₁ h₂
      (hb'.trans hp)
  exact ⟨⟨h.ratio,h.fits,hs,h.estimate,hD,he,fun u hu => (leg u hu).2⟩,
    fun u hu => (leg u hu).1⟩

theorem result (hν : IsFreeBoundaryState betaChi ν) (hh : ∃ α C, Growth ν α C)
    (ρ : Spacing) : ∃ D ≥ (1:ℝ), HeightBound hν ρ D := by
  obtain ⟨D,hD,hU⟩ := uniform hν hh ρ
  exact ⟨D,hD,bound hD hU⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Elevation
end
