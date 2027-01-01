module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Exterior

/-! The averaged exterior variable reads only the field support of the remaining measurements. No reference site is needed to evaluate it. -/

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
    {D : Set (Point 2)}
    (he : ∀ l, l ≠ i → ∀ x ∈ legRegion K Y (w.get l), ∀ b : A,
      Measurable[info D] fun ω => (U.read ω x).mass b)
    (hF : ∀ l, l ≠ i → Measurable[info D] (f l))

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
include he in
theorem readable_mass (v : Remaining Y w A i) :
    Measurable[info D] fun ω => (remainingLaw K Y w U i ω).mass v := by
  let L := univ.filter fun j : ↥(sites K Y w) =>
    ∃ l : Index w, l ≠ i ∧ j.val ∈ legRegion K Y (w.get l)
  have hr : UniqueCFT.Report.Reads L (fun x => (Survey.residual K Y w i x).mass v) := by
    intro x y h
    change (∏ j : Other w i, singleDraw K Y w j.val (v j) x) =
      ∏ j : Other w i, singleDraw K Y w j.val (v j) y
    refine prod_congr rfl fun j _ => Survey.focused_read K Y w j.val (v j) x y (fun j' hj => ?_)
    exact h _ (mem_filter.mpr ⟨mem_univ _,j.val,j.property,(mem_filter.mp hj).2⟩)
  refine @Meet.Mixing.Private.local_read A (Field 2) _ (info D) _ U.read
    0 _ _ hr ?_
  intro j hj b
  obtain ⟨l,hl,hj'⟩ := (mem_filter.mp hj).2
  exact he l hl _ hj' b

omit [MeasurableSingletonClass A] in
include he hF in
theorem readable {G : Beyond Y w A i → ℝ} (hG : Test G 1) :
    Measurable[info D] (leftover Y w i U f K G) := by
  have hu : Measurable[info D] (farther w i f) := by
    let _ : MeasurableSpace (Field 2) := info D
    exact Measurable.of_eval fun j => hF j.val j.property
  refine measurable_sum _ fun v _ => ?_
  exact (readable_mass Y w i U he v).mul (hG.1.comp (hu.prodMk measurable_const))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
