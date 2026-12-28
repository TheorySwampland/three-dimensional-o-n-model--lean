module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Panel

/-! Finite angular reports selecting magnetic decisions are stable
under the shortfall operation. Product limits and finite density
approximations therefore give both comparisons on the full table. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {H R : ι → Set Site} {h : Realizes ν S p u Q}
  {I Ω : Type*} [MeasurableSpace Ω] {g : I → Annulus t} {B D : ι → Set Site}
  {ρ η : ι → Measure Spin} {M N : Measure Ω} {x : Ω → I → ℝ}
  {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {q : ι → Spin → α} {F : α → Decision I} {Y : α → Ω → ℝ}
  {m : ι → Reading}

inductive Piecewise (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ) (g : I → Annulus t)
    (B : ι → Set Site) : (ι → Reading) → Prop
  | mk {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (q : ι → Spin → α) (F : α → Decision I)
    (hq : ∀ i, Measurable (q i)) (hb : ∀ᶠ i in l, DependsOn (q i) (B i)) :
    Piecewise h l j g B (switched h j g q F)

theorem Piecewise.valid (hm : Piecewise h l j g B m) (hS : IsRawField S) (i : ι) :
    Valid (m i) := by
  cases hm with
  | mk q F hq hb => exact switched_valid h hS hq i

theorem Piecewise.on_table (hm : Piecewise h l j g B m)
    (hg : Supported h l j D g) (hs : ∀ᶠ i in l, B i ⊆ D i) :
    ∀ᶠ i in l, DependsOn (m i) (D i) := by
  cases hm with
  | mk q F hq hb => exact switched_on hg ((hb.and hs).mono fun _ hi => hi.1.mono hi.2)

theorem Piecewise.short (hm : Piecewise h l j g B m) {c : ℝ} (hc : 0 < c) :
    Piecewise h l j g B (fun i σ => shortfall c (m i σ)) := by
  cases hm with
  | mk q F hq hb =>
    let T (a) : Decision I :=
      ⟨(F a).count,(F a).label,
        ⟨fun z => shortfall c ((F a).score z),continuous_const.max
          (continuous_const.sub (continuous_const.mul (F a).score.continuous))⟩,
        fun z => shortfall_bound hc.le ((F a).range z).1⟩
    exact Piecewise.mk q T hq hb

def StepDensity (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ) (g : I → Annulus t)
    (B D : ι → Set Site) (ρ η : ι → Measure Spin) : Prop :=
  ∀ δ > (0:ℝ), ∃ C > (0:ℝ), ∃ m, Piecewise h l j g B m ∧ Approximates l D ρ η m C δ

variable [∀ i, IsProbabilityMeasure (ρ i)] [∀ i, IsFiniteMeasure (η i)]
  [IsFiniteMeasure M] [IsFiniteMeasure N] [l.NeBot]

omit [l.NeBot] in
theorem Panel.of_piecewise (hp : Panel h l j g B ρ η M N x) (hS : IsRawField S)
    (hx : Measurable x) (hm : Piecewise h l j g B m) : Projects l ρ η M N m := by
  cases hm with
  | mk q F hq hb => exact hp.projects hS hx hq hb F

theorem Panel.compare (hp : Panel h l j g B ρ η M N x) (hS : IsRawField S)
    (hx : Measurable x) (hac : M ≪ N) (hr : StepDensity h l j g B D ρ η) :
    Mutual l D ρ η := by
  refine compare_density hac fun δ hd => ?_
  obtain ⟨C,hc,m,hm,he⟩ := hr _ hd
  refine ⟨C,hc,m,he,fun c ht => ?_⟩
  exact hp.of_piecewise hS hx (hm.short ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
