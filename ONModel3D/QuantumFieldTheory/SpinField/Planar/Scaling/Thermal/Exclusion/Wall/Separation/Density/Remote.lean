module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Unbounded

/-! Passage from magnetic weak vanishing to physical weak vanishing
on the entire upper side. No bound on the lateral extent of the
angular reading is required. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density

open Filter MeasureTheory StatisticalMechanics Critical Uniqueness
open scoped Topology InnerProductSpace
open Selection.Threshold (Fiber)
open Detection.Positive.Cross (Space)
open Detection.Positive.Cross renaming Frame → PhysicalFrame
open Detection.Positive.Transfer (plane)
open Detection.Mixing (PositivePlane Order Projection)
open Stiffness.Markov (upper lower)
open Stress.Fixed.Gap.Report renaming Test → TestBound

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {j : ι → ℕ} {h : Realizes ν S p u Q}
    {P : Fiber} [CompleteSpace P.E] {l : Filter ι} {C : PhysicalFrame P l} {W Z : ι → Reading}
    {V : ι → Space} {Ω y : P.E}

theorem physical_zero (hc : PositivePlane C) (ho : ∀ χ, Order P χ)
    (hΩ : Ω ∈ P.magnetic) (ha : Represents C (fun _ _ => 1) Ω)
    (hb : ∀ i, ‖V i‖ ≤ 1) (hv : ∀ i, ∀ᵐ σ ∂vacuum, |V i σ| ≤ 1)
    (hm : ∀ x ∈ P.magnetic, Tendsto (fun i => ⟪V i,C.lift i x⟫_ℝ) l (𝓝 0)) :
    Projection C V 0 := by
  obtain ⟨O,hO,ht⟩ := ha
  have hd : ∀ᶠ i in l, ∀ᵐ σ ∂vacuum, |V i σ| ≤ O i σ := by
    filter_upwards [hO] with i hi
    filter_upwards [hi,hv i] with σ h₁ h₂
    simpa only [h₁,predictOld,integral_const,probReal_univ,one_smul] using h₂
  intro z
  rw [inner_zero_left]
  refine (tendsto_iff_ultrafilter _ _ _).mpr fun U hU => ?_
  let A : PhysicalFrame P (U : Filter ι) := ⟨C.lift,fun x => (C.norm x).mono_left hU⟩
  have hp : PositivePlane A := by
    intro x hx
    obtain ⟨a,h₁,h₂⟩ := hc x hx
    exact ⟨a,h₁.filter_mono hU,h₂.mono_left hU⟩
  obtain ⟨x,_,hx⟩ := Detection.Mixing.project A (V := V) zero_le_one (.of_forall hb)
  have he := magnetic_projection hp ho hΩ (V := O) (ht.mono_left hU) hx
    (.of_forall hb) (hd.filter_mono hU)
  have hz := inner_self_eq_zero.mp (tendsto_nhds_unique (hx x) ((hm x he).mono_left hU))
  simpa only [hz,inner_zero_left] using hx z

theorem MagneticSpan.remote (hd : MagneticSpan h j C) (hS : IsRawField S)
    (hc : PositivePlane C) (ho : ∀ χ, Order P χ)
    (hΩ : Ω ∈ P.magnetic) (ha : Represents C (fun _ _ => 1) Ω)
    (hw : ∀ i, TestBound (W i) 1) (hs : ∀ᶠ i in l, DependsOn (W i) (upper 2 0))
    (hz : WeakZero h l j W)
    (hZ : ∀ᶠ i in l, Measurable (Z i) ∧ Integrable (Z i) vacuum ∧
      DependsOn (Z i) (lower 2 0)) (hy : Represents C Z y) :
    Tendsto (fun i => ∫ σ, Z i σ * W i σ ∂vacuum) l (𝓝 0) := by
  choose V hb hv using fun i => angular (hw i)
  have h₁ : ∀ i, ∀ᵐ σ ∂vacuum, |V i σ| ≤ 1 :=
    fun i => (hv i).mono fun σ h' => by rw [h']; exact (hw i).2 σ
  have h₂ := physical_zero hc ho hΩ ha hb h₁
    (fun _ hx => hd.limit hS hw hs hz (fun i => ⟨hb i,hv i⟩) hx)
  obtain ⟨X,hX,ht⟩ := hy
  have he := Detection.Positive.Disk.Cone.evaluate h₂ (.of_forall hb) ht
  rw [inner_zero_left] at he
  refine he.congr' ?_
  filter_upwards [hs,hZ,hX] with i hi hj hk
  exact (angular_pair (hw i) hi hj.1 hj.2.1 hj.2.2 (hv i) hk).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density
