module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Units

/-! The plane argument now requires only physical one-point
translation tests. Those can be made independently of the exterior
observation, the lower modes, and the width of the passage. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density

open Analytic.Parallel.Experiment (Law rescale rescale_widths)
open Filter MeasureTheory StatisticalMechanics Critical Uniqueness
open scoped Topology
open QFTInfra.Foundation
open Selection.Threshold (Fiber)
open Detection.Positive.Cross renaming Frame → PhysicalFrame
open Detection.Mixing (RegularHeat)
open Delete.Exterior (Motion)
open Stiffness.Markov (upper lower)
open Stress.Fixed.Gap.Report renaming Test → TestBound
open Analytic (Widths)
open Analytic.Walk (Priced)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {a : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {j : ι → ℕ} {h : Realizes ν S p a Q}
    {P : Fiber} [CompleteSpace P.E] {l : Filter ι} {C : PhysicalFrame P l}
    {r d N : ι → ℕ} {x : ι → ℤ} {b c m t s v w q L : ℝ} {X : ι → Reading}
    {R : ι → Pair} {I : Type*} {g : Sheet h l j t I} {D : ι → Set Site}
    {T : Motion P} {A : (ι → Reading) → Prop} {V : Fin 3 → ι → Reading}

theorem PassageData.of_law
    (h₀ : PassageData h j C r d N (fun i => ⌊q*N i⌋₊) x b c)
    (hq : 0 < q) (hq' : q ≤ 1)
    (hd : Tendsto (fun i => (d i:ℝ)/N i) l (𝓝 v))
    (hv : c ≤ v) (hv' : v ≤ b) (h₁ : v+c/4 ≤ w) (h₂ : b-v+c/4 ≤ w)
    (he : ∀ᶠ i in l, ∀ y ∈ D i, y ∉ box ⌊w*N i⌋₊)
    (hX : Priced l N X) (hx : ∀ᶠ i in l, ⇑(R i).X = vertical (x i) (X i))
    (hg : g.On (fun _ => lower 2 0))
    (hm : 0 < m) (hb : ∀ᶠ i in l, m ≤ ((fieldMeasure (R i)).mass : ℝ))
    (hs : ∀ᶠ i in l, D i ⊆ upper 2 0 ∧ DependsOn (R i).X (upper 2 0) ∧
      DependsOn (R i).Y (lower 2 0))
    (hu : UniformSecond l (fun i => ⇑(R i).X))
    (hy : ∀ F : Decision I, ∃ y, Represents C (fun i τ => (R i).Y τ * g.score F i τ) y)
    (hr : RegularHeat P) (hp : 0 < s)
    (ho : PointMode C T s d (fun i => ⌊q*N i⌋₊) A)
    (hY : ∀ Y, A Y → Priced l N Y)
    (hL : 0 < L) (hV : ∀ k, Widths l N 3 L (V k))
    (hl : Law l N 1 V X) :
    Discards h l j g D (fun i => (normalizedLaw (fieldMeasure (R i))).toMeasure) := by
  have hc := h₀.positive
  have hz : 0 < clearance c := lt_min one_pos (by positivity)
  have hL' : 0 < clearance c ^ 3 * L := by positivity
  have hw := rescale_widths hz hV
  refine h₀.of_first hq hq' hd hv hv' h₁ h₂ he hX hx hg hm hb hs hu hy hr hp ho hY
    hL' hw ?_
  intro Y h₃ W hW hD _ U hU u hu'
  obtain ⟨_,_,hA,hA'⟩ := hX
  obtain ⟨_,_,hB,hB'⟩ := hY Y h₃
  have hf := (corridor_tube h₀.grows hc hv h₁ h₂ he hu').fits h₀.grows
    h₀.position hd hA' hB' hw hD hU
  exact hf.first_of_law h₀.twist hW hA hB hL' ((hl.scale hz).restrict hU)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density
