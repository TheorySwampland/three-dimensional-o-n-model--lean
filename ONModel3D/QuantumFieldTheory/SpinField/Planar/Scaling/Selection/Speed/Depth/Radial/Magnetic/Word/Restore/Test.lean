module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Readable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Fiber

/-! Test an inner variable against every bounded function of all the other legs. Only the prescribed exterior field enters the conditional forecast. -/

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

open Recovery.Strong.Magnetic (info)
open QFTInfra.Foundation (Point)
local notation "Space" => Field 2

variable {A : Type} [Fintype A] {m : ℕ}
    {K : Channel (width m) A} (Y : Signal.Mark → ℕ × Finset Site)
    (w : List Signal.Mark) (i : Index w) (U : Sensor Space A)
    (μ : ProbabilityMeasure Space) (f : Index w → Space → ℝ)
local notation "R" => Record Y w A
local notation "B" => Beyond Y w A i
local notation "Z" => Y (w.get i)
local notation "J" => outcome K Y w U μ
local notation "O" => external (A := A) Y w i f
local notation "S" => selected (A := A) (Ω := Space) Y w i

variable (hc : Meet.Mixing.Interior K)
    (hd : ∀ j, j ≠ i → Disjoint (legRegion K Y (w.get i)) (legRegion K Y (w.get j)))
local notation "Q" => fun ω => branch hc (Z).2 (Z).1 (U.read ω)

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    (hf : ∀ i, Measurable (f i)) {D : Set (Point 2)}
    (he : ∀ l, l ≠ i → ∀ x ∈ legRegion K Y (w.get l), ∀ b : A,
      Measurable[info D] fun ω => (U.read ω x).mass b)
    (hF : ∀ l, l ≠ i → Measurable[info D] (f l)) {X : Space → ℝ} {δ : ℝ}

include hd hf he hF in
theorem test (hX : Limited μ.toMeasure X)
    (hs : ∀ Z' : Space → ℝ, Measurable[info D] Z' → (∀ᵐ ω ∂μ.toMeasure, |Z' ω| ≤ 1) →
      ∀ ε > (0:ℝ), Weak μ.toMeasure Q X Z' (δ+ε))
    (L : ℝ) (hL : 0 ≤ L) (W : Space × R → ℝ) (hW : Measurable[outside Y w i f A] W)
    (hw : ∀ᵐ x ∂J, |W x| ≤ L) :
    |(∫ x, (J)[X ∘ Prod.fst | keys S] x * W x ∂J) -
      ∫ x, X x.1 * W x ∂J| ≤ (2*δ)*L := by
  refine factor (measured_key Y w i) (Survey.external_measurable Y w i f hf)
    (hX.comp (Survey.outcome_first K Y w U μ)) ?_ hL hW hw
  intro G hG ε hε
  exact combine Y w i U μ f hc hd hf hG hX
    (hs _ (readable Y w i U f he hF hG) (.of_forall (leftover_bound Y w i U f hG.2)) ε hε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
