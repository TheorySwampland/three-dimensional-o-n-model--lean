module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Wall

/-!
# Conditioning separated insertions at their own radii

The exact Gibbs update of any one cube leaves every remaining
observation untouched. Absolute values are introduced only after all
the updates, preserving the first absolute moment of each prediction.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Construction Construction.WallGate
open scoped Topology


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {m : ℕ}
    {x : Fin m → Site} {q : Fin m → ℕ} {X : Fin m → Observable}

theorem ApartAt.outside (hx : ApartAt x q) {i j : Fin m} (hij : i ≠ j)
    {u : Site} (hu : u ∈ box (q j)) : x j + u - x i ∉ box (q i - 1) := by
  intro he
  have hb := norm_sub_le (x j + u - x i) u
  rw [show x j + u - x i - u = x j - x i by abel, ← dist_eq_norm, dist_comm] at hb
  have hm := mem_box_norm.mp (Critical.Cut.box_subset (Nat.sub_le (q i) 1) he)
  linarith only [hb, hm, hx hij, mem_box_norm.mp hu,
    Nat.cast_nonneg (α := ℝ) (q i), Nat.cast_nonneg (α := ℝ) (q j)]

private theorem spectator (hx : ApartAt x q)
    (hs : ∀ i, DependsOn (X i) (box (q i) : Set Site)) (i : Fin m) :
    DependsOn (Transfer.group X x (Finset.univ.erase i)) {u | u - x i ∉ box (q i - 1)} := by
  intro σ τ he
  refine Finset.prod_congr rfl fun j hj => hs j fun u hu => ?_
  exact he (x j + u) (hx.outside (Finset.mem_erase.mp hj).1.symm hu)

private theorem factor (x : Fin m → Site) (X : Fin m → Observable) (i : Fin m)
    (Z : Observable) (σ : SpinConfiguration 2) :
    boxWord x (Function.update X i Z) σ =
      Z (QFTInfra.Lattice.MaximalCorrelation.translate (x i) σ) * Transfer.group X x (Finset.univ.erase i) σ := by
  rw [boxWord, Transfer.group, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rfl

private theorem update (hν : IsFreeBoundaryState betaChi ν) (hx : ApartAt x q)
    (hb : ∀ i, IsBoundedObservable (X i)) (hs : ∀ i, DependsOn (X i) (box (q i) : Set Site))
    (i : Fin m) :
    (∫ σ, boxWord x (Function.update X i (gibbsAverage (box (q i - 1)) (X i))) σ ∂ν.toMeasure) =
      ∫ σ, boxWord x X σ ∂ν.toMeasure := by
  have h := integral_wall_mul hν (x i) (hb i) (Transfer.group_bounded hb x _) (spectator hx hs i)
  simp only [factor]
  refine h.symm.trans ?_
  simp only [← factor x X i, Function.update_eq_self]

theorem ApartAt.condition (hx : ApartAt x q) (hν : IsFreeBoundaryState betaChi ν)
    (hq : ∀ i, 0 < q i) (hb : ∀ i, IsBoundedObservable (X i))
    (hs : ∀ i, DependsOn (X i) (box (q i) : Set Site)) :
    Transfer.productWord ν X x =
      ∫ σ, boxWord x (fun i => gibbsAverage (box (q i - 1)) (X i)) σ ∂ν.toMeasure := by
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
    · exact (wall_dependsOn (hq i) (hb i).1 (hs i)).mono
        (Finset.coe_subset.mpr Finset.sdiff_subset)
    · exact hs i
  have hall (s : Finset (Fin m)) :
      (∫ σ, boxWord x (F s) σ ∂ν.toMeasure) = ∫ σ, boxWord x X σ ∂ν.toMeasure := by
    induction s using Finset.induction_on with
    | empty => simp [F]
    | @insert i s hi ih =>
      have he : F (insert i s) =
          Function.update (F s) i (gibbsAverage (box (q i - 1)) (F s i)) := by
        funext j
        by_cases hij : j = i
        · subst j
          simp [F, hi]
        · simp [F, hij]
      rw [he, update hν hx (hb' s) (hd s) i, ih]
  simpa [F] using! (hall Finset.univ).symm

/-- A uniform bound per observation, for every order and choice of radii. -/
def ProductControl (ν : ProbabilityMeasure (SpinConfiguration 2)) (C : ℝ) : Prop :=
  ∀ {m : ℕ} {x : Fin m → Site} {q : Fin m → ℕ} {X : Fin m → Observable},
    (∀ i, 2 ≤ q i) → ApartAt x q → (∀ i, IsBoundedObservable (X i)) →
    (∀ i, DependsOn (X i) (box (q i) : Set Site)) →
    |Transfer.productWord ν X x| ≤ C ^ m * ∏ i, prediction (X i) (q i)

theorem productControl (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ProductControl ν C := by
  obtain ⟨C, hC, hc⟩ := cost_inner ht
  refine ⟨C, hC, ?_⟩
  intro m x q X hq hx hb hs
  have hp : ∀ i, 0 < q i := fun i => lt_of_lt_of_le (by decide) (hq i)
  rw [hx.condition hν hp hb hs]
  simp only [fun i => prediction_wall (hb i).1 (q i)]
  exact abs_integral_le_integral_abs.trans (hx.walls hν hC hp (fun i => hc _ (hq i))
    (fun i => (hb i).gibbsAverage _) (fun i => wall_dependsOn (hp i) (hb i).1 (hs i)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact
end
