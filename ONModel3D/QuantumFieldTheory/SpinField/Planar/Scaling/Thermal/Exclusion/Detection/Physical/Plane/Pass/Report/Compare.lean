module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Pass.Report.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Direct

/-! Read the same report under two references. The larger
refresh gives finite density approximations. With a chosen
smaller hole, only one direction of comparison is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Pass

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open StatisticalMechanics Critical Uniqueness QFTInfra.Foundation
open Recovery (location)
open Recovery.Block (Contains Generates)
open Recovery.Cell (read Row)
open Metric (ball)
open NonGaussian (betaChi)
open Turn (center level size_limit level_limit face bandAt)
open Selection.Network.Eliminate.Origin.Outside (turn turn_preserving turn_embedding)
open Forward (Forecast Layout Split letter key letter_on key_measurable indexed_forecast)
open scoped Classical Topology

variable {ν : ProbabilityMeasure Patch.Spin} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {h : Realizes ν S p u Q}
    {t w s d a : ℝ} {D E : Set (Point 2)} {b c : ℕ → Recovery.Cut}
    {U : Ultrafilter ℕ} {m k : ℕ} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
    {P : ι → Pair} {W : Ultrafilter ι} {R : ℕ → Set Site}

variable {J : ℕ → Set Site} {A : ι → Set Site}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Patch.Spin} {G : Ξ → Field 2}

def hold (J R : ℕ → Set Site) (n : ℕ) := J n ∪ R n

def reference (J R : ℕ → Set Site) (n : ℕ) := replaced (hold J R n) (J n)

structure Ring (h : Realizes ν S p u Q) (t w s d : ℝ) (J : ℕ → Set Site) : Prop where
  small : d ≤ w/2
  left : ∀ᶠ n in atTop, bandAt h t w s n ⊆ J n
  right : ∀ᶠ n in atTop, J n ⊆ face h t w s n
  gap : ∀ᶠ n in atTop, J n ⊆ (Collar.table h (ball (center t) d) n)ᶜ

theorem Aperture.layer (f : Aperture h t w s R) (r : Ring h t w s d J) :
    ∀ᶠ n in atTop, Layer (whole h t w s R n) (face h t w s n) (remote h t w s R n)
      (hold J R n) (J n) (bandAt h t w s n) := by
  filter_upwards [r.left,r.right,f.off,f.layout] with n h₁ h₂ h₃ h₄
  have hh : bandAt h t w s n ⊆ face h t w s n := Set.sdiff_subset
  refine ⟨?_,Set.union_subset_union h₁ Set.Subset.rfl,?_,h₄.overlap⟩
  · rw [whole,remote,← Set.union_assoc,Set.union_eq_self_of_subset_right hh]
  refine Set.Subset.antisymm ?_ fun _ hx => ⟨h₂ hx,.inl hx⟩
  rintro x ⟨hx,hy|hy⟩
  · exact hy
  exact (Set.disjoint_left.mp h₃ hy hx).elim

theorem Aperture.compare (f : Aperture h t w s R) (r : Ring h t w s d J)
    (c : Collar.Sample h ρ π G)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hj : Tendsto j (W : Filter ι) atTop) (hf : Collar.Forecast h W j t (face h t w s ∘ j) A)
    (hm : ∀ᶠ i in (W : Filter ι), 0 < ((fieldMeasure (P i)).mass : ℝ))
    (hp : Turn.Tests h W j t w s w P)
    (hz : ∀ᶠ i in (W : Filter ι), DependsOn (P i).source
      (Collar.table h (ball (center t) d) (j i)))
    (he : Dominates W (fun i => (Collar.table h (ball (center t) d) (j i))ᶜ)
      (fun _ => vacuum) (fun i => (normalizedLaw (fieldMeasure (P i))).toMeasure)) :
    let μ := fun i => (normalizedLaw (fieldMeasure (P i))).toMeasure
    Dominates W (whole h t w s R ∘ j) (reference J R ∘ j) μ ∧
      StepDensity h W j (complete h W j t hS (face h t w s ∘ j)) (remote h t w s R ∘ j)
        (whole h t w s R ∘ j) (reference (bandAt h t w s) R ∘ j) μ := by
  have hsub (n) : Collar.table h (ball (center t) d) n ⊆
      Collar.table h (ball (center t) (w/2)) n :=
    Set.preimage_mono (Metric.ball_subset_ball r.small)
  have hu := f.trial c hν hS hQ hj hf hm hp (hz.mono fun i hi => hi.mono (hsub _))
    (he.smaller (.of_forall fun _ => Set.compl_subset_compl.mpr (hsub _)))
  have hh : ∀ᶠ i in (W : Filter ι),
      hold J R (j i) ⊆ (Collar.table h (ball (center t) d) (j i))ᶜ := by
    filter_upwards [hj.eventually f.far,hj.eventually r.gap] with i hi hr
    refine Set.union_subset hr fun x hx h' => ?_
    exact (Metric.mem_ball.mp h').not_ge
      ((show d ≤ 5*w/2 by linarith only [r.small,f.width]).trans (hi x hx))
  have hL : ∀ᶠ i in (W : Filter ι), Layer ((whole h t w s R ∘ j) i) ((face h t w s ∘ j) i)
      ((remote h t w s R ∘ j) i) ((hold J R ∘ j) i) ((J ∘ j) i) ((bandAt h t w s ∘ j) i) :=
    hj.eventually (f.layer r)
  have hd := he.smaller hh
  exact ⟨Forward.trial_direct hS hL hu hm (hd.smaller (.of_forall fun _ => Set.inter_subset_right)),
    (hu.reported hm).density hS hL (hd.smaller (hL.mono fun _ hi => hi.retain))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Pass
end
