module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Physical

/-! The other output keys and all other representatives are
measurable on each physical exterior, including empty exteriors. -/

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
local notation "B" => external (A := A) Y w i f

open Recovery.Layer.Band.Tree (outer extra glue extract glue_extract extra_glue extract_glue)
open Recovery.Letter (Word)
variable {a : Site} {r l n : ℕ} (e : Output Y w A i ≃ (↥(outer l n) → A))

    (Q : Recovery.Letter.Sensor A a r)

local notation "E" => Ring.complete e (selected (Ω := Spin) Y w i)


open Stress.Fixed.Construction.Mesh.Root
open Recovery.Layer.Band (domain)

variable {i j : Index w}

omit [MeasurableSingletonClass A] [Fintype A] in
theorem external_leg (h : j ≠ i) :
    Measurable[outsideInfo Y w i f A] (fun x : Spin × R => f j x.1) :=
  ((measurable_pi_apply (⟨j,h⟩ : Other w i)).comp measurable_fst).comp
    (comap_measurable (external (A := A) Y w i f))


theorem external_key (h : j ≠ i) :
    Ring.keys (selected (Ω := Spin) (A := A) Y w j) ≤ outsideInfo Y w i f A := by
  have ht : Measurable[outsideInfo Y w i f A] (selected (Ω := Spin) (A := A) Y w j) :=
    ((measurable_pi_apply (⟨j,h⟩ : Other w i)).comp measurable_snd).comp
      (comap_measurable (external (A := A) Y w i f))
  rintro s ⟨u,_,rfl⟩
  exact ht (Set.Finite.measurableSet (Set.toFinite u))

theorem original_key : Ring.keys (selected (Ω := Spin) (A := A) Y w i) ≤
    (inferInstance : MeasurableSpace (Spin × R)) := by
  rintro s ⟨u,_,rfl⟩
  exact measurable_selected (Ω := Spin) Y w i (Set.Finite.measurableSet (Set.toFinite u))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
