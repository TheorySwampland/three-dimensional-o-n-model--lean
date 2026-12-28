module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Predict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Predict.Prefix

/-!
# White prediction using at most nine known rectangles
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement


open Critical NonGaussian MeasureTheory Filter
open Scaling.Equator.Window
open Report.White.Predict

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}

/-- Six bounding faces and one initial segment for each axis. -/
def NineStep (hν : IsFreeBoundaryState betaChi ν) : Prop :=
  ∃ d : Ramp.Rate, ∀ᶠ r : ℕ in atTop, ∀ c : Site, ∀ K : Finset (Site × Site), K.card ≤ 9 →
    Ramp.Step d (Ramp.White.table hν (susceptibility ν r)) c r (K.biUnion Report.Layer.rect)

theorem NineStep.strip (hs : NineStep hν) : Report.Layer.StripBudget ν := by
  obtain ⟨d,hd⟩ := hs
  let b := Ramp.White.enlarge d
  apply Budget.strip hν b.price_pos
  filter_upwards [hd, tendsto_natCast_atTop_atTop.eventually_ge_atTop
    ((2*b.H)^(4*b.p))] with r hr hsize
  intro c K hk P Q hp hq hP hQ
  have ha := Ramp.White.enlarge_step (hr c K hk)
  exact ha.bound hν (Ramp.White.point_bound hν r (le_max_right _ _))
    hsize hp hq hP hQ

theorem NineStep.iteration (hs : NineStep hν) : Iteration ν := by
  obtain ⟨d,hd⟩ := hs
  refine ⟨Ramp.White.enlarge d,?_⟩
  filter_upwards [hd] with r hr
  exact ⟨_,Ramp.White.panelFee hν (susceptibility ν r),
    Ramp.White.point_bound hν r (le_max_right _ _),
    Ramp.White.enlarge_step (hr 0 ∅ (by decide))⟩

theorem NineStep.shield (hs : NineStep hν) : Shield ν :=
  shield_of_strip hν hs.strip hs.iteration

theorem NineStep.predict (hs : NineStep hν) : Report.White.Predict ν :=
  hs.shield.predict hν

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement
end
