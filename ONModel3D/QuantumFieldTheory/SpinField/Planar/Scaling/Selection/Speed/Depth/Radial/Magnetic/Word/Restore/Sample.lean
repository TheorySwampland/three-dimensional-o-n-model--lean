module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Remainder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Factor

/-! Evaluate bounded signed tests on the actual product of the field and the entire survey record. -/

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

variable [MeasurableSpace A] [MeasurableSingletonClass A] (hf : ∀ i, Measurable (f i))
    {G : Beyond Y w A i → ℝ} {X : Ω → ℝ} {H : Output Y w A i → ℝ}

include hd hf in
theorem sample (hG : Test G 1) (hX : Limited μ.toMeasure X) (hH : UnitTest H) :
    (∫ p, G ((O) p) * (X p.1 * H (p.2 i)) ∂J) =
      ∫ x, leftover Y w i U f K G x * (X x * ((Q) x).mean H) ∂μ.toMeasure := by
  have hx := hX.comp (Survey.outcome_first K Y w U μ)
  have hg : Limited J (G ∘ O) :=
    ⟨hG.1.comp (Survey.external_measurable Y w i f hf),.of_forall fun _ => hG.2 _⟩
  have hh : Limited J (H ∘ S) :=
    ⟨(measurable_of_finite H).comp (Survey.measurable_selected Y w i),.of_forall fun _ => hH _⟩
  have hi := (hg.mul (hx.mul hh)).integrable
  refine (Measure.integral_compProd hi).trans (integral_congr_ae (.of_forall fun x => ?_))
  change (∫ o, G ((O) (x,o)) * (X x * H (o i)) ∂finiteLaw (device K Y w U x).mass) = _
  rw [integral_finiteLaw (fun o => ((device K Y w U x).positive o).le)]
  exact device_weight Y w i U f hc hd G x (X x) H

include hc hd hf in
theorem sample_field (hG : Test G 1) (hX : Limited μ.toMeasure X) :
    (∫ p, G ((O) p) * X p.1 ∂J) =
      ∫ x, leftover Y w i U f K G x * X x ∂μ.toMeasure := by
  simpa only [Law.mean_const,mul_one] using
    sample Y w i U μ f hc hd hf hG hX (H := fun _ => 1) (fun _ => abs_one.le)

include hd hf in
theorem sample_output (hG : Test G 1) (hH : UnitTest H) :
    (∫ p, G ((O) p) * H (p.2 i) ∂J) =
      ∫ x, leftover Y w i U f K G x * ((Q) x).mean H ∂μ.toMeasure := by
  simpa only [one_mul] using sample Y w i U μ f hc hd hf hG
    (X := fun _ => 1) ⟨measurable_const,.of_forall fun _ => abs_one.le⟩ hH

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
