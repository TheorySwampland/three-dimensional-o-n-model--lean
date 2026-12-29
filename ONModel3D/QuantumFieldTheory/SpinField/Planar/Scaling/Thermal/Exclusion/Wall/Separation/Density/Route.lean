module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Vertical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.WallTransport

/-! The lower point stays fixed while the upper point travels
through the hole. An open interval of starting positions is supplied
by the two first predictions and the physical projection on a plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density

open Filter MeasureTheory StatisticalMechanics Critical Uniqueness
open scoped Topology
open Selection.Threshold (Fiber)
open Detection.Positive.Cross renaming Frame → PhysicalFrame
open Detection.Mixing (PositivePlane Order)
open Stiffness.Markov (upper)
open Stress.Fixed.Gap.Report renaming Test → TestBound
open Stress.Fixed (prediction IsBoundedObservable)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {a : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {j : ι → ℕ} {h : Realizes ν S p a Q}
    {P : Fiber} [CompleteSpace P.E] {l : Filter ι} {C : PhysicalFrame P l}
    {Ω : P.E} {r d N q : ι → ℕ} {x : ι → ℤ} {b c : ℝ} {X Y W : ι → Reading}

def Paid (l : Filter ι) (q : ι → ℕ) (X : ι → Reading) : Prop :=
  ∃ B > (0:ℝ), ∀ᶠ i in l, IsBoundedObservable (X i) ∧
    DependsOn (X i) (box (q i) : Set Site) ∧ prediction (X i) (q i) ≤ B

def route (N d : ι → ℕ) (x : ι → ℤ) (X Y W : ι → Reading) (u : ℝ) (i : ι) : ℝ :=
  ∫ σ, (vertical (x i + ⌊u*N i⌋) (X i) σ * behind (d i) (Y i) σ) * W i σ ∂vacuum

structure PassageData (h : Realizes ν S p a Q) (j : ι → ℕ) (C : PhysicalFrame P l)
    (r d N q : ι → ℕ) (x : ι → ℤ) (b c : ℝ) : Prop where
  span : MagneticSpan h j C
  raw : IsRawField S
  cone : PositivePlane C
  order : ∀ χ, Order P χ
  unit : ∃ Ω ∈ P.magnetic, Represents C (fun _ _ => 1) Ω
  localize : Detection.Mixing.Local C r d
  twist : Current.BoundedTwist
  grows : Tendsto N l atTop
  position : Tendsto (fun i => ((x i + (d i:ℤ) : ℤ):ℝ)/N i) l (𝓝 b)
  size : Tendsto (fun i => (r i:ℝ)/N i) l (𝓝 c)
  positive : 0 < c
  margin : ∀ᶠ i in l, 0 < r i ∧ r i ≤ d i
  small : ∀ᶠ i in l, 2 ≤ q i ∧ 128*q i ≤ r i

theorem PassageData.start (h₀ : PassageData h j C r d N q x b c)
    (hX : Paid l q X) (hY : Paid l q Y) (hw : ∀ i, TestBound (W i) 1)
    (hs : ∀ᶠ i in l, DependsOn (W i) (upper 2 0)) (hz : WeakZero h l j W) :
    ∀ᶠ u : ℝ in 𝓝 (c/2-b), Tendsto (route N d x X Y W u) l (𝓝 0) := by
  obtain ⟨Ω,hΩ,ho⟩ := h₀.unit
  obtain ⟨A,hA,h₁⟩ := hX
  obtain ⟨B,_,h₂⟩ := hY
  filter_upwards [entry h₀.grows h₀.position h₀.size h₀.positive
    (h₀.small.mono fun _ hi => hi.2)] with u hu
  let s := fun i => centers (x i + ⌊u*N i⌋ + d i)
  let T := fun i => (![(X i),(Y i)] : Fin 2 → Reading)
  have hm := h₀.span.word h₀.raw h₀.cone h₀.order hΩ ho hw hs hz h₀.localize h₀.margin
    h₀.twist (lt_max_of_lt_left hA : 0 < max A B) (x := s) (X := T)
    (q := fun i _ => q i)
  refine (hm ?_).congr (fun i => ?_)
  · filter_upwards [hu,h₀.small,h₁,h₂] with i hi hj hk ht
    rw [add_right_comm (x i) (d i:ℤ)] at hi
    obtain ⟨hap,hin⟩ := inside hi.1 hi.2
    refine ⟨hap,fun k => ⟨hj.1,hin k,?_⟩⟩
    fin_cases k
    · exact ⟨hk.1,hk.2.1,hk.2.2.trans (le_max_left ..)⟩
    exact ⟨ht.1,ht.2.1,ht.2.2.trans (le_max_right ..)⟩
  unfold s T route
  rw [place]

variable {E J : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [Fintype J] {K : Set ℝ}

theorem PassageData.carry (h₀ : PassageData h j C r d N q x b c)
    (hX : Paid l q X) (hY : Paid l q Y) (hw : ∀ i, TestBound (W i) 1)
    (hs : ∀ᶠ i in l, DependsOn (W i) (upper 2 0)) (hz : WeakZero h l j W)
    (hk : IsPreconnected K) (hi : K ∈ 𝓝 (c/2-b)) (he : 0 ∈ K)
    (ha : ∀ U : Ultrafilter ι, (U : Filter ι) ≤ l → ∀ t ∈ K,
      Analytic.Around E J (U : Filter ι) (route N d x X Y W) t) :
    Tendsto (fun i => ∫ σ, (vertical (x i) (X i) σ * W i σ) *
      behind (d i) (Y i) σ ∂vacuum) l (𝓝 0) := by
  refine (zero_along hk hi he (h₀.start hX hY hw hs hz) fun U hU =>
    Analytic.along (ha U hU)).congr (fun i => ?_)
  simp only [route,zero_mul,Int.floor_zero,add_zero,mul_right_comm _ (behind _ _ _)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density
end
