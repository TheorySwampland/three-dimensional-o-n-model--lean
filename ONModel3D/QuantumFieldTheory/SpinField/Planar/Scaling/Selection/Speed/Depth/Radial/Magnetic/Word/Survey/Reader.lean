module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Center

/-! The exterior endpoint kernel only uses the exterior true
representatives and the initial letters read by their own
reports. No center reference is charged to this kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Finset Reference
open Meet.Erase (inputs rows)
open UniqueCFT.Report (Law)
open Signal (Mark)
open Profile (Panel)
open scoped Classical

variable {A : Type} [Fintype A] {b : ℕ} (K : Channel b A)
    (Y : Signal.Mark → ℕ × Finset Site) (m : Fin 2 → A → ℝ)
    (w : List Signal.Mark)

open MeasureTheory ProbabilityTheory Real
open Meet.Mixing (mean)
open Meet.Mixing.Private (observe array)
open UniqueCFT.Observation (finiteLaw finiteLaw_probability integral_finiteLaw)
open scoped ProbabilityTheory ENNReal

local notation "Spin" => SpinConfiguration 2
variable (U : Sensor Spin A) (μ : ProbabilityMeasure Spin)

local notation "V" => sites K Y w
local notation "R" => Record Y w A

open UniqueCFT.Report (Reads)
variable (i : Index w)

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    (f : Index w → Spin → ℝ) (hf : ∀ j, Measurable (f j))

local notation "M" => outcome K Y w U μ
local notation "Z" => Beyond Y w A i
local notation "X" => Kernel.deterministic (f i) (hf i)
local notation "W" => externalKernel K Y w U i f hf
local notation "B" => external Y w i f

open Recovery.Layer.Band.Tree (outer extra glue extract glue_extract extra_glue extract_glue)
open Recovery.Letter (Word)
variable {a : Site} {r l n : ℕ} (e : Output Y w A i ≃ (↥(outer l n) → A))

    (Q : Recovery.Letter.Sensor A a r)

local notation "E" => Ring.complete e (selected (Ω := Spin) Y w i)


open Stress.Fixed.Construction.Mesh.Root
open Recovery.Layer.Band (domain)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem remaining_local (σ τ : Spin)
    (h : ∀ j, j ≠ i → ∀ k ∈ legRegion K Y (w.get j), U.read σ k = U.read τ k) :
    remainingLaw K Y w U i σ = remainingLaw K Y w U i τ := by
  let S := (univ.erase i).biUnion (focused K Y w)
  ext t
  refine Law.array_local (p := fun j : ↥V => U.read σ j.val)
    (q := fun j : ↥V => U.read τ j.val) (f := fun y => (residual K Y w i y).mass t)
    (S := S) ?_ ?_
  · intro x y hxy
    change (∏ j : Other w i, singleDraw K Y w j.val (t j) x) = ∏ j : Other w i, singleDraw K Y w j.val (t j) y
    exact prod_congr rfl fun j _ => focused_read K Y w j.val (t j) x y
      (fun u hu => hxy u (mem_biUnion.mpr ⟨j.val,mem_erase.mpr ⟨j.property,mem_univ _⟩,hu⟩))
  intro k hk
  obtain ⟨j,hj,hk⟩ := mem_biUnion.mp hk
  exact h j (mem_erase.mp hj).1 k.val (mem_filter.mp hk).2

omit [MeasurableSingletonClass A] in
theorem external_local {S : Set Site} {g : Spin → Spin} (hg : Measurable g)
    (hv : ∀ j, j ≠ i → DependsOn (f j ∘ g) S)
    (hu : ∀ j, j ≠ i → ∀ k ∈ legRegion K Y (w.get j), DependsOn (fun σ => U.read (g σ) k) S) :
    DependsOn (Kernel.comap W g hg) S := by
  intro σ τ h
  have he : farther w i f (g σ) = farther w i f (g τ) :=
    funext fun j => hv j.val j.property h
  have hr := remaining_local K Y w U i (g σ) (g τ) (fun j hj k hk => hu j hj k hk h)
  have hk : remainingKernel K Y w U i (g σ) = remainingKernel K Y w U i (g τ) :=
    congrArg (fun v : Law (Remaining Y w A i) => finiteLaw v.mass) hr
  rw [Kernel.comap_apply,Kernel.comap_apply,externalKernel,Kernel.prod_apply,Kernel.prod_apply,hk]
  change (Measure.dirac (farther w i f (g σ))).prod _ =
    (Measure.dirac (farther w i f (g τ))).prod _
  rw [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
