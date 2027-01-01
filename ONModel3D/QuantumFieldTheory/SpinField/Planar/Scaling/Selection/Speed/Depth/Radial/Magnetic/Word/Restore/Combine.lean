module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Sample

/-! Keep the same predicted score for both tests on the measured survey. Only the other outputs are averaged in the exterior test. -/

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
    {G : Beyond Y w A i → ℝ} {X : Ω → ℝ} {δ : ℝ}

include hd hf in
theorem combine (hG : Test G 1) (hX : Limited μ.toMeasure X)
    (h : Weak μ.toMeasure Q X (leftover Y w i U f K G) δ) :
    Controlled J S (X ∘ Prod.fst) (G ∘ O) δ := by
  obtain ⟨r,hr,h₁,h₂⟩ := h
  refine ⟨r,hr,?_,fun u hu => ?_⟩
  · change |(∫ p, G ((O) p) * X p.1 ∂J) - ∫ p, G ((O) p) * r (p.2 i) ∂J| ≤ _
    rwa [sample_field Y w i U μ f hc hd hf hG hX,sample_output Y w i U μ f hc hd hf hG hr]
  have h₀ : Test (fun _ : B => (1:ℝ)) 1 := ⟨measurable_const,fun _ => abs_one.le⟩
  have h₃ := sample Y w i U μ f hc hd hf h₀ hX hu
  have h₄ := sample_output Y w i U μ f hc hd hf h₀ (hr.mul hu)
  simp only [one_mul,leftover,Law.mean_const] at h₃ h₄
  change |(∫ p, X p.1 * u (p.2 i) ∂J) - ∫ p, r (p.2 i) * u (p.2 i) ∂J| ≤ _
  rw [h₃,h₄]
  exact h₂ u hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
