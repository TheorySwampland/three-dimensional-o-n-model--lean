module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Cost

/-! The same projected leg is controlled under either a larger finite cube or the free state. The original point normalization no longer appears in the cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Report (Test)
open WallGate.Door (predict)
open StatisticalMechanics (move)
open Meet.Marker (word mix rest)
open Finset
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {μ : ProbabilityMeasure Ω} {x : Site} {n r : ℕ}
    {H X Y : Observable} {C D K η : ℝ}


structure Leg (μ : ProbabilityMeasure Ω) (X Y : Observable) (r : ℕ) (D η : ℝ) : Prop where
  positive : 0 < r
  original : IsBoundedObservable X
  inner : DependsOn X (box r : Set Site)
  surrogate : Test Y D
  outer : DependsOn Y (box r : Set Site)
  cap : ∀ σ, |predict r X σ| ≤ D
  state : wallReading μ (Y-X) r ≤ η
  cube : wallReading (freeCube r) (Y-X) r ≤ η

variable (h : Leg μ X Y r D η)
include h

theorem Leg.bound : IsBoundedObservable Y := ⟨h.surrogate.1,D,h.surrogate.2⟩

theorem Leg.projected (σ : Ω) : |predict r Y σ| ≤ D :=
  h.surrogate.mean (StatisticalMechanics.updateLaw betaChi (box (r-1)) σ).toMeasure

theorem Leg.error (σ : Ω) : |predict r X σ - predict r Y σ| = |predict r (Y-X) σ| := by
  rw [abs_sub_comm]
  let p := StatisticalMechanics.updateLaw betaChi (box (r-1)) σ
  exact congrArg abs (integral_sub' (h.bound.integrable p) (h.original.integrable p)).symm

theorem Leg.infinite (hν : IsFreeBoundaryState betaChi μ) (x : Site) :
    (∫ σ, |relocate x (predict r X) σ - relocate x (predict r Y) σ| ∂μ.toMeasure) ≤ η := by
  have hi := (h.bound.sub h.original).gibbsAverage (box (r-1))
  have hv : MeasurePreserving (StatisticalMechanics.shift x) μ.toMeasure μ.toMeasure :=
    (Threshold.state_of_free hν).stationary _
  simp only [relocate,Function.comp_apply,h.error]
  unfold predict
  rw [← integral_map hv.aemeasurable hi.1.abs.aestronglyMeasurable,hv.map_eq]
  exact h.state

theorem Leg.finite (hc : Cost C) (hC : 0 < C) (hn : 2*r ≤ n) (hx : x ∈ box n) :
    (∫ σ, |relocate x (predict r X) σ - relocate x (predict r Y) σ|
      ∂(freeCube n).toMeasure) ≤ C * η := by
  have hb := h.bound.sub h.original
  have hs : DependsOn (Y-X) (box r : Set Site) :=
    fun _ _ he => congrArg₂ (· - ·) (h.outer he) (h.inner he)
  have hu := (wall_dependsOn h.positive hb.1 hs).mono (coe_subset.mpr sdiff_subset)
  simp only [relocate,Function.comp_apply,h.error]
  exact (hc h.positive hn hx (hb.gibbsAverage _) hu).trans (mul_le_mul_of_nonneg_left h.cube hC.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace
end
