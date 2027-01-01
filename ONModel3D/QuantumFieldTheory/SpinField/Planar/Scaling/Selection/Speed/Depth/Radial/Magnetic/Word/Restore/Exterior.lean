module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Combine

/-! Record the other band readings and the other private reports only. The external sigma algebra contains each of their individual observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Reference Finset MeasureTheory
open Survey (Index Record Other Remaining Output Beyond sites legRegion draw singleDraw
  device remainingLaw external farther selected outcome)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Stress.Fixed.Gap.Report (Test)
open UniqueCFT.Report (Law)
open UniqueCFT.Observation (finiteLaw integral_finiteLaw)
open Meet.Mixing.Private (observe)
open scoped Classical ProbabilityTheory

variable {A Ω : Type} [Fintype A] [MeasurableSpace Ω] {m : ℕ}
    {K : Channel (width m) A} (Y : Signal.Mark → ℕ × Finset Site)
    (w : List Signal.Mark) (i : Index w) (U : Sensor Ω A)
    (μ : ProbabilityMeasure Ω) (f : Index w → Ω → ℝ)
local notation "R" => Record Y w A
local notation "B" => Beyond Y w A i
local notation "Z" => Y (w.get i)
local notation "J" => outcome K Y w U μ
local notation "O" => external (A := A) Y w i f
local notation "S" => selected (A := A) (Ω := Ω) Y w i

variable (hc : Meet.Mixing.Interior K)
    (hd : ∀ j, j ≠ i → Disjoint (legRegion K Y (w.get i)) (legRegion K Y (w.get j)))
local notation "Q" => fun ω => branch hc (Z).2 (Z).1 (U.read ω)

variable [MeasurableSpace A] [MeasurableSingletonClass A] {l : Index w}

abbrev outside (A : Type) [MeasurableSpace A] :=
  (inferInstance : MeasurableSpace (Beyond Y w A i)).comap (external (A := A) Y w i f)

omit [Fintype A] [MeasurableSingletonClass A] [MeasurableSpace Ω] in
theorem outside_leg (hl : l ≠ i) :
    Measurable[outside Y w i f A] (fun x : Ω × R => f l x.1) :=
  ((measurable_pi_apply (⟨l,hl⟩ : Other w i)).comp measurable_fst).comp
    (comap_measurable (O))

omit [MeasurableSpace Ω] in
theorem outside_key (hl : l ≠ i) :
    keys (selected (Ω := Ω) (A := A) Y w l) ≤ outside Y w i f A := by
  have hm : Measurable[outside Y w i f A] (selected (Ω := Ω) (A := A) Y w l) :=
    ((measurable_pi_apply (⟨l,hl⟩ : Other w i)).comp measurable_snd).comp
      (comap_measurable (O))
  rintro s ⟨u,_,rfl⟩
  exact hm (Set.Finite.measurableSet (Set.toFinite u))

theorem measured_key :
    keys (S) ≤ (inferInstance : MeasurableSpace (Ω × R)) := by
  rintro s ⟨u,_,rfl⟩
  exact Survey.measurable_selected Y w i (Set.Finite.measurableSet (Set.toFinite u))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
