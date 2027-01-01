module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Reader

/-! Produce the raw ring model of a physical leg. All other legs
keep their positions and their observed keys. Only the hidden
interior is supplied with independent letters. -/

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

variable [StandardBorelSpace A] [Nonempty A]

abbrev outsideInfo (A : Type) [MeasurableSpace A] :=
  (inferInstance : MeasurableSpace (Beyond Y w A i)).comap (external (A := A) Y w i f)

set_option maxHeartbeats 800000 in
include hf in
theorem hidden {δ : ℝ} {τ : Spin → Spin} (hτ : MeasurePreserving τ μ.toMeasure μ.toMeasure)
    (h : l ≤ n) (hd : ∀ j, j ≠ i →
    Disjoint (legRegion K Y (w.get i)) (legRegion K Y (w.get j)))
    (hs : ∀ t, ∀ σ, (Recovery.Layer.Band.Tree.panel Q (outer l n) σ).mass t =
      observe U V (singleDraw K Y w i (e.symm t)) (τ σ))
    (hQ : Q.Small n (domain n) δ)
    (hi : DependsOn (f i ∘ τ) (Block.region a r (box l) : Set Site))
    (hv : ∀ j, j ≠ i → DependsOn (f j ∘ τ) (Block.region a r (domain n) : Set Site)ᶜ)
    (hu : ∀ j, j ≠ i → ∀ k ∈ legRegion K Y (w.get j),
      DependsOn (fun σ => U.read (τ σ) k) (Block.region a r (domain n) : Set Site)ᶜ) :
    Ring.Hidden μ M (selected (Ω := Spin) Y w i) (outsideInfo Y w i f A)
      (fun y => f i y.1) l n δ := by
  let b₀ : Law A := U.read (Stress.Fixed.exterior 0) 0
  let p := filler b₀ l
  let P := neutral Q b₀ l
  have hc := joint_model K Y w U μ i f hf e p P hτ h hd (fun v σ => by
    rw [show P = neutral Q b₀ l from rfl, neutral_weight Q b₀ h,hs])
  let x : Spin × R → ℝ := f i ∘ Prod.fst
  let T : Recovery.Letter.Model μ ((M).prod p) (x ∘ Prod.fst) (B ∘ Prod.fst) E l 1 :=
    ⟨a,r,P,fun _ => Kernel.comap X τ hτ.measurable,
      fun _ => Kernel.comap W τ hτ.measurable,hc,fun _ σ ω hστ => by
      change Measure.dirac ((f i ∘ τ) σ) = Measure.dirac ((f i ∘ τ) ω)
      rw [hi hστ],fun _ => external_local K Y w U i f hf hτ.measurable hv hu, neutral_small P n⟩
  refine ⟨ℝ,Z,A,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    e,p,inferInstance,x,B,T,(hf i).comp measurable_fst,external_measurable Y w i f hf,
    rfl,?_,neutral_active Q b₀ hQ l⟩
  exact comap_measurable x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
