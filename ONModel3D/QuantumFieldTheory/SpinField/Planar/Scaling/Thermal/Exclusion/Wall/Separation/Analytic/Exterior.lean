module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Variation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Product

/-! An exterior angular reading is held fixed while all the separated
insertions are projected onto their own walls. The exterior reading
can depend on an infinite set of sites. Its modulus is discarded only
after the signed Gibbs averages have been taken. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic

open MeasureTheory NonGaussian
open Stress.Fixed (IsBoundedObservable gibbsAverage prediction)
open Stress.Fixed.Construction (boxWord integral_wall_mul prediction_wall wall_dependsOn)
open Stress.Fixed.Construction.WallGate (cost_inner)
open Stress.Fixed.Gap.Compact (ApartAt)
open Stress.Fixed.Gap.Report renaming Test → TestBound
open Stress.Fixed.Construction.Transfer (group group_bounded)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {m : ℕ}
    {x : Fin m → Site} {q : Fin m → ℕ} {X : Fin m → Stress.Fixed.Observable}
    {H : Stress.Fixed.Observable}

def Exterior (H : Stress.Fixed.Observable) (x : Fin m → Site) (q : Fin m → ℕ) : Prop :=
  ∀ i, DependsOn H {u | u - x i ∉ box (q i - 1)}

private theorem single (hν : IsFreeBoundaryState betaChi ν) (hx : ApartAt x q)
    (hb : ∀ i, IsBoundedObservable (X i)) (hs : ∀ i, DependsOn (X i) (box (q i) : Set Site))
    (hH : IsBoundedObservable H) (he : Exterior H x q) (i : Fin m) :
    (∫ σ, boxWord x X σ * H σ ∂ν.toMeasure) =
      ∫ σ, boxWord x (Function.update X i (gibbsAverage (box (q i - 1)) (X i))) σ *
        H σ ∂ν.toMeasure := by
  have ht := Stress.Fixed.Gap.Compact.spectator hx hs i
  have hd : DependsOn (fun σ => group X x (Finset.univ.erase i) σ * H σ)
      {u | u - x i ∉ box (q i - 1)} :=
    fun _ _ hv => congrArg₂ (· * ·) (ht hv) (he i hv)
  have hh := integral_wall_mul hν (x i) (hb i)
    ((group_bounded hb x (Finset.univ.erase i)).mul hH) hd
  simp only [Stress.Fixed.Gap.Compact.factor,mul_assoc]
  refine Eq.trans ?_ hh
  simp only [← mul_assoc,← Stress.Fixed.Gap.Compact.factor x X i,Function.update_eq_self]

theorem Exterior.condition (he : Exterior H x q) (hν : IsFreeBoundaryState betaChi ν)
    (hx : ApartAt x q) (hq : ∀ i, 0 < q i)
    (hb : ∀ i, IsBoundedObservable (X i)) (hs : ∀ i, DependsOn (X i) (box (q i) : Set Site))
    (hH : IsBoundedObservable H) :
    (∫ σ, boxWord x X σ * H σ ∂ν.toMeasure) =
      ∫ σ, boxWord x (fun i => gibbsAverage (box (q i - 1)) (X i)) σ * H σ ∂ν.toMeasure := by
  let F (s : Finset (Fin m)) (i : Fin m) :=
    if i ∈ s then gibbsAverage (box (q i - 1)) (X i) else X i
  have hb' (s : Finset (Fin m)) (i : Fin m) : IsBoundedObservable (F s i) := by
    unfold F
    split
    · exact (hb i).gibbsAverage _
    · exact hb i
  have hd (s : Finset (Fin m)) (i : Fin m) : DependsOn (F s i) (box (q i) : Set Site) := by
    unfold F
    split
    · exact (wall_dependsOn (hq i) (hb i).1 (hs i)).mono (Finset.coe_subset.mpr Finset.sdiff_subset)
    · exact hs i
  have hall (s : Finset (Fin m)) :
      (∫ σ, boxWord x X σ * H σ ∂ν.toMeasure) =
        ∫ σ, boxWord x (F s) σ * H σ ∂ν.toMeasure := by
    induction s using Finset.induction_on with
    | empty => simp [F]
    | @insert i s hi ih =>
      have hF : F (insert i s) =
          Function.update (F s) i (gibbsAverage (box (q i - 1)) (F s i)) := by
        funext j
        by_cases hij : j = i
        · subst j
          simp [F,hi]
        simp [F,hij]
      rw [hF]
      exact ih.trans (single hν hx (hb' s) (hd s) hH he i)
  simpa [F] using! hall Finset.univ

def ExteriorBound (ν : ProbabilityMeasure (SpinConfiguration 2)) (C : ℝ) : Prop :=
  ∀ {m : ℕ} {x : Fin m → Site} {q : Fin m → ℕ} {X : Fin m → Stress.Fixed.Observable}
    {H : Stress.Fixed.Observable}, (∀ i, 2 ≤ q i) → ApartAt x q →
    (∀ i, IsBoundedObservable (X i)) → (∀ i, DependsOn (X i) (box (q i) : Set Site)) →
    TestBound H 1 → Exterior H x q →
    |∫ σ, boxWord x X σ * H σ ∂ν.toMeasure| ≤ C^m * ∏ i, prediction (X i) (q i)

theorem exterior_bound (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C > (0:ℝ), ExteriorBound ν C := by
  obtain ⟨C,hC,hc⟩ := cost_inner ht
  refine ⟨C,hC,?_⟩
  intro m x q X H hq hx hb hs hH he
  have hp : ∀ i, 0 < q i := fun i => lt_of_lt_of_le (by decide) (hq i)
  rw [he.condition hν hx hp hb hs ⟨hH.1,1,hH.2⟩]
  let Y := fun i => gibbsAverage (box (q i - 1)) (X i)
  have hY (i) : IsBoundedObservable (Y i) := (hb i).gibbsAverage _
  have hi : Integrable (boxWord x Y) ν.toMeasure := (group_bounded hY x Finset.univ).integrable ν
  simp only [fun i => prediction_wall (hb i).1 (q i)]
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) hi.abs (.of_forall fun σ => ?_)).trans
      (hx.walls hν hC hp (fun i => hc _ (hq i)) hY
        (fun i => wall_dependsOn (hp i) (hb i).1 (hs i))))
  change |boxWord x Y σ * H σ| ≤ |boxWord x Y σ|
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hH.2 σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic
end
