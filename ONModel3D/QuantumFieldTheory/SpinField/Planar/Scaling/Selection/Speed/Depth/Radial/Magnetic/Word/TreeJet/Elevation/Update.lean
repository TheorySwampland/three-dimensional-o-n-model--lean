module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Elevation.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Projected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Update

/-! Raise an inner Gibbs update without changing the prediction at the translated outer wall. -/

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

variable {X : Observable} {b s w n : ℕ} {p y : Site} {D : ℝ}

theorem tower (hx : IsBoundedObservable X) (hb : b ≤ s) :
    predict s (predict b X) = predict s X :=
  gibbsAverage_tower (Critical.Cut.box_subset (Nat.sub_le_sub_right hb 1)) hx

theorem raised (hx : IsBoundedObservable X) (hp : Test (predict s X) D)
    (p : Site) (b : ℕ) : Test (relocate p (predict (max b s) X)) D := by
  have h : Test (predict (max b s) X) D := by
    rw [← tower hx (le_max_right b s)]
    refine ⟨((hx.gibbsAverage _).gibbsAverage _).1,fun σ => ?_⟩
    exact hp.mean (StatisticalMechanics.updateLaw betaChi (box (max b s-1)) σ).toMeasure
  exact h.comp (StatisticalMechanics.continuous_shift _).measurable

open QFTInfra.LatticeMaximalCorrelation renaming shift → push

theorem place (p y : Site) (X : Observable) :
    relocate p X ∘ StatisticalMechanics.shift (-y) = push (p-y) X := by
  funext σ
  change X (StatisticalMechanics.shift p (StatisticalMechanics.shift (-y) σ)) = _
  refine congrArg X ?_
  funext x
  simp only [StatisticalMechanics.shift,QFTInfra.LatticeMaximalCorrelation.translate]
  exact congrArg σ (by abel)

theorem same_wall (hx : IsBoundedObservable X) (hy : p-y ∈ box n)
    (hb : 0 < b) (hw : b+n ≤ w) (hs : s+n ≤ w) :
    predict w (relocate p (predict (max b s) X) ∘ StatisticalMechanics.shift (-y)) =
    predict w (relocate p (predict b X) ∘ StatisticalMechanics.shift (-y)) := by
  rw [place,place]
  exact (Stress.Fixed.Gap.Screen.Flow.push_tower hx hy
    (by omega : max b s + n ≤ w) (by omega)).trans
    (Stress.Fixed.Gap.Screen.Flow.push_tower hx hy hw hb).symm

variable {I : Type} {Y : I → Observable} {ν : ProbabilityMeasure Ω}

theorem same_report (hν : IsFreeBoundaryState betaChi ν) (hx : IsBoundedObservable X)
    (hy : ∀ i, Test (Y i) 1)
    (he : ∀ i, DependsOn (Y i) (StatisticalMechanics.move p (box s) : Set Site)ᶜ) (b : ℕ) :
    Thick.forecast ν Y (relocate p (predict b X)) =
    Thick.forecast ν Y (relocate p (predict (max b s) X)) := by
  rcases le_total s b with h|h
  · rw [max_eq_left h]
  rw [max_eq_right h]
  funext i
  have hc : IsBoundedObservable (Y i) := ⟨(hy i).1,1,(hy i).2⟩
  have hp : IsBoundedObservable (predict b X) := hx.gibbsAverage _
  have ht := (Replace.full hν _).at_site hp hc (he i)
  rw [tower hx h] at ht
  unfold Thick.forecast
  simp_rw [mul_comm (Y i _) _]
  rw [ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Elevation
end
