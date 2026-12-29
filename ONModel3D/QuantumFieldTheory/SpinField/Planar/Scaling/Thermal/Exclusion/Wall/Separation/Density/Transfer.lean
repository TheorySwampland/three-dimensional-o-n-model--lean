module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Corridor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Erasure

/-! The angular transfer on one side of a plane. The insertion
at the other end of the passage is tested only on energy modes.
No analytic continuation, limit table, or initial vanishing is
assumed for the angular tests. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density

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

theorem PassageData.of_first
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
    (hf : ∀ Y, A Y → ∀ W : ι → Reading, (∀ i, TestBound (W i) 1) →
      (∀ᶠ i in l, DependsOn (W i) (D i)) → WeakZero h l j W →
      ∀ U : Ultrafilter ι, (U : Filter ι) ≤ l → ∀ u ∈ corridor b c,
        (testAt N d x X Y W V b v u (clearance c)).First U) :
    Discards h l j g D (fun i => (normalizedLaw (fieldMeasure (R i))).toMeasure) := by
  refine Density.discard h₀.raw hg hm hb hs hu hy hr hp ho.modes ?_
  intro Z hZ
  refine ⟨hZ.localize ?_,?_⟩
  · filter_upwards [h₀.small,h₀.margin] with i hi hj
    omega
  intro W hw hw' hs' hz
  obtain ⟨Y,hy₀,hy',rfl⟩ := hZ
  obtain ⟨_,_,hA,hA'⟩ := hX
  obtain ⟨_,_,hB,hB'⟩ := hY _ hy₀
  have hw₁ (i) : TestBound (W i) 1 := ⟨hw i,hw' i⟩
  have hw₂ : ∀ᶠ i in l, DependsOn (W i) (upper 2 0) :=
    (hs.and hs').mono fun _ h' => h'.2.mono h'.1.1
  have hc := h₀.positive
  have hh := hv.trans hv'
  have hj := h₀.carry (E := Point 2) (J := Fin 3) (paid hA' hA hq hq') hy' hw₁ hw₂ hz
    isPreconnected_Icc (corridor_start hc hh) (corridor_end hc hh)
    (fun U hU u hu' => (corridor_tube h₀.grows hc hv h₁ h₂ he hu').around
      h₀.grows h₀.position hd hA' hB' hV hs' hU h₀.twist hw₁ hA hB hL
      (hf _ hy₀ _ hw₁ hs' hz U hU u hu'))
  refine hj.congr' ?_
  filter_upwards [hx] with i hi
  rw [hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density
