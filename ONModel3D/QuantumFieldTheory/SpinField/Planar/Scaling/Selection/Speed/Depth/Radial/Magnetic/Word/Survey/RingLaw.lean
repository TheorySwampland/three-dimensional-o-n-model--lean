module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.OutsideInfo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Fiber

/-! Uniform ring separation on the actual measure with all of
the selected private observations retained. -/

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

open Critical NonGaussian

def Localized (l n : ℕ) (δ : ℝ) :=
  ∃ (a : Site) (r : ℕ) (Q : Recovery.Letter.Sensor A a r)
    (e : Output Y w A i ≃ (↥(outer l n) → A)) (τ : Spin → Spin),
    MeasurePreserving τ μ.toMeasure μ.toMeasure ∧
    (∀ t, ∀ σ, (Recovery.Layer.Band.Tree.panel Q (outer l n) σ).mass t =
      observe U V (singleDraw K Y w i (e.symm t)) (τ σ)) ∧
    Q.Small n (domain n) δ ∧
    DependsOn (f i ∘ τ) (Block.region a r (box l) : Set Site) ∧
    (∀ j, j ≠ i → DependsOn (f j ∘ τ) (Block.region a r (domain n) : Set Site)ᶜ) ∧
    (∀ j, j ≠ i → ∀ k ∈ legRegion K Y (w.get j),
      DependsOn (fun σ => U.read (τ σ) k) (Block.region a r (domain n) : Set Site)ᶜ)

set_option maxHeartbeats 1000000 in
theorem ring_law (hν : IsFreeBoundaryState betaChi μ) (ht : Current.BoundedTwist) :
    ∃ η H c : ℝ, 0 < η ∧ 0 < H ∧ 0 < c ∧
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      [StandardBorelSpace A] [Nonempty A] {b l n : ℕ} {K : Channel b A}
      {Y : Signal.Mark → ℕ × Finset Site} {w : List Signal.Mark}
      {U : Sensor Spin A} {f : Index w → Spin → ℝ}, l ≤ n →
      (∀ i, Measurable (f i)) → (∀ i σ, |f i σ| ≤ 1) →
      (∀ i j, j ≠ i → Disjoint (legRegion K Y (w.get i)) (legRegion K Y (w.get j))) →
      (∀ i, Localized K Y w U μ i f l n η) →
      Meet.Marker.Ring (outcome K Y w U μ) (observedAt Y w Prod.snd)
        (fun i => outsideInfo Y w i f A) (fun i y => f i y.1) 1
        (2*(H * (1+(n:ℝ))^2 * exp (-(c*((n:ℝ)-l))))) := by
  obtain ⟨η,H,c,hη,hH,hc,ha⟩ := Ring.annuli hν ht
  refine ⟨η,H,c,hη,hH,hc,?_⟩
  intro A _ _ _ _ _ b l n K Y w U f h hf h₁ hd hv
  refine ha («R» := fun i => selected (Ω := Spin) (A := A) Y w i) (m := l) (n := n)
    (fun i => ?_) (fun i => original_key Y w)
    (fun i => (external_measurable (A := A) Y w i f hf).comap_le)
    (fun i => .of_forall fun y => h₁ i y.1)
    (fun i j hij => external_key Y w f hij) (fun i j hij => external_leg Y w f hij)
    (fun i => (hf i).comp measurable_fst)
  obtain ⟨a,r,Q,e,τ,hτ,hs,hQ,hi,ho,hu⟩ := hv i
  exact hidden K Y w U μ i f hf e Q hτ h (hd i) hs hQ hi ho hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
