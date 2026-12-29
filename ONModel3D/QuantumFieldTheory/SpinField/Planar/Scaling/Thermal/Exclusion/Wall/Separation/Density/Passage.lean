module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Erasure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Physical

/-! Apply vertical Ward continuation to the lower point tests and
then use finite thermal sums on the actual cut plane. The observed
upper side need not have bounded spatial extent. -/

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
open Analytic.Parallel (VerticalWard)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {a : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {j : ι → ℕ} {h : Realizes ν S p a Q}
    {P : Fiber} [CompleteSpace P.E] {l : Filter ι} {C : PhysicalFrame P l}
    {r d N q : ι → ℕ} {x : ι → ℤ} {b c m t s : ℝ} {X : ι → Reading}
    {R : ι → Pair} {I : Type*} {g : Sheet h l j t I} {D : ι → Set Site}
    {T : Motion P} {A : (ι → Reading) → Prop} {K : Set ℝ}

theorem PassageData.discard (h₀ : PassageData h j C r d N q x b c)
    (hX : Paid l q X) (he : ∀ᶠ i in l, ⇑(R i).X = vertical (x i) (X i))
    (hg : g.On (fun _ => lower 2 0))
    (hm : 0 < m) (hb : ∀ᶠ i in l, m ≤ ((fieldMeasure (R i)).mass : ℝ))
    (hs : ∀ᶠ i in l, D i ⊆ upper 2 0 ∧ DependsOn (R i).X (upper 2 0) ∧
      DependsOn (R i).Y (lower 2 0))
    (hu : UniformSecond l (fun i => ⇑(R i).X))
    (hy : ∀ F : Decision I, ∃ y, Represents C (fun i τ => (R i).Y τ * g.score F i τ) y)
    (hr : RegularHeat P) (hp : 0 < s) (hd : PointMode C T s d q A)
    (hk : IsPreconnected K) (hi : K ∈ 𝓝 (c/2-b)) (hzero : 0 ∈ K)
    (ha : ∀ Y, A Y → ∀ W : ι → Reading, (∀ i, TestBound (W i) 1) →
      (∀ᶠ i in l, DependsOn (W i) (D i)) → ∀ U : Ultrafilter ι, (U : Filter ι) ≤ l →
        ∀ u ∈ K, VerticalWard U (fun i => (N i:ℝ)) W (route N d x X Y W) u) :
    Discards h l j g D (fun i => (normalizedLaw (fieldMeasure (R i))).toMeasure) := by
  refine Density.discard h₀.raw hg hm hb hs hu hy hr hp hd.modes ?_
  intro Z hZ
  refine ⟨hZ.localize ?_,?_⟩
  · filter_upwards [h₀.small,h₀.margin] with i h₁ h₂
    omega
  intro W hw hw' hs' hz
  obtain ⟨Y,hY,hY',rfl⟩ := hZ
  have hw₁ (i) : TestBound (W i) 1 := ⟨hw i,hw' i⟩
  have hw₂ : ∀ᶠ i in l, DependsOn (W i) (upper 2 0) :=
    (hs.and hs').mono fun _ h' => h'.2.mono h'.1.1
  have hv := h₀.carry (E := Point 2) (J := Fin 3) hX hY' hw₁ hw₂ hz hk hi hzero
    (fun U hU u hu' => (ha Y hY W hw₁ hs' U hU u hu').around h₀.twist
      (tendsto_natCast_atTop_atTop.comp (h₀.grows.mono_left hU)) hw₁)
  refine hv.congr' ?_
  filter_upwards [he] with i hi'
  rw [hi']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density
