module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-!
# Joint free-box prediction estimate

Resample one strict interior at a time in the presence of the remaining
observables, preserving the signed product until all interiors have been
resampled. Only the final integral of absolute wall functions uses the
comparison with product marginals.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open QFTInfra.Lattice.MaximalCorrelation (translate)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r : ℕ}
    {x : Fin n → Site} {X : Fin n → Observable} {C : ℝ}

theorem Apart.outside (hx : Apart x r) {i j : Fin n} (hij : i ≠ j)
    {u : Site} (hu : u ∈ box r) : x j + u - x i ∉ box (8 * r) := by
  intro he
  have hb := norm_sub_le (x j + u - x i) u
  rw [show x j + u - x i - u = x j - x i by abel, ← dist_eq_norm, dist_comm] at hb
  have hm := mem_box_norm.mp he
  push_cast at hm
  linarith [hx hij, mem_box_norm.mp hu, Nat.cast_nonneg (α := ℝ) r]

private theorem rest_spectator (hx : Apart x r)
    (hs : ∀ i, DependsOn (X i) (box r : Set Site)) (i : Fin n) :
    DependsOn (fun σ => ∏ j ∈ Finset.univ.erase i, X j (translate (x j) σ))
      {u | u - x i ∉ box (r - 1)} := by
  intro σ τ he
  refine Finset.prod_congr rfl fun j hj => hs j fun u hu => ?_
  exact he (x j + u) fun hm =>
    hx.outside (Finset.mem_erase.mp hj).1.symm hu (Cut.box_subset (by omega) hm)

private theorem rest_bounded (x : Fin n → Site) (hX : ∀ i, IsBoundedObservable (X i)) (i : Fin n) :
    IsBoundedObservable (fun σ => ∏ j ∈ Finset.univ.erase i, X j (translate (x j) σ)) := by
  choose b hb using fun j => (hX j).2
  exact ⟨Finset.measurable_fun_prod _ (fun j _ => ((hX j).translate _).1),
    ∏ j ∈ Finset.univ.erase i, b j, fun σ => by
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => hb j _⟩

private theorem factor_update (x : Fin n → Site) (X : Fin n → Observable) (i : Fin n)
    (Z : Observable) (σ : SpinConfiguration 2) :
    boxWord x (Function.update X i Z) σ =
      Z (translate (x i) σ) * ∏ j ∈ Finset.univ.erase i, X j (translate (x j) σ) := by
  rw [boxWord, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private theorem update_one (hν : IsFreeBoundaryState betaChi ν) (hx : Apart x r)
    (hX : ∀ i, IsBoundedObservable (X i)) (hs : ∀ i, DependsOn (X i) (box r : Set Site))
    (i : Fin n) :
    (∫ σ, boxWord x (Function.update X i (gibbsAverage (box (r - 1)) (X i))) σ ∂ν.toMeasure) =
      ∫ σ, boxWord x X σ ∂ν.toMeasure := by
  have h := integral_wall_mul hν (x i) (hX i) (rest_bounded x hX i) (rest_spectator hx hs i)
  simp only [factor_update]
  refine h.symm.trans ?_
  simp only [← factor_update x X i, Function.update_eq_self]

theorem integral_boxWord_wall (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r)
    (hx : Apart x r) (hX : ∀ i, IsBoundedObservable (X i))
    (hs : ∀ i, DependsOn (X i) (box r : Set Site)) :
    (∫ σ, boxWord x X σ ∂ν.toMeasure) =
      ∫ σ, boxWord x (fun i => gibbsAverage (box (r - 1)) (X i)) σ ∂ν.toMeasure := by
  let F (s : Finset (Fin n)) (i : Fin n) :=
    if i ∈ s then gibbsAverage (box (r - 1)) (X i) else X i
  have hb (s : Finset (Fin n)) (i : Fin n) : IsBoundedObservable (F s i) := by
    unfold F
    split
    · exact (hX i).gibbsAverage _
    · exact hX i
  have hd (s : Finset (Fin n)) (i : Fin n) : DependsOn (F s i) (box r : Set Site) := by
    unfold F
    split
    · exact (wall_dependsOn hr (hX i).1 (hs i)).mono (Finset.coe_subset.mpr Finset.sdiff_subset)
    · exact hs i
  have hall (s : Finset (Fin n)) :
      (∫ σ, boxWord x (F s) σ ∂ν.toMeasure) = ∫ σ, boxWord x X σ ∂ν.toMeasure := by
    induction s using Finset.induction_on with
    | empty => simp [F]
    | @insert i s hi ih =>
      have he : F (insert i s) =
          Function.update (F s) i (gibbsAverage (box (r - 1)) (F s i)) := by
        funext j
        by_cases hij : j = i
        · subst j
          simp [F, hi]
        · simp [F, hij]
      rw [he, update_one hν hx (hb s) (hd s) i, ih]
  simpa [F] using (hall Finset.univ).symm

/-- The signed multi-slot estimate holds for arbitrary bounded Borel
observations on the closed cubes, even when they read the outer layer. -/
theorem WallBound.estimate (hw : WallBound ν x r C) (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (hx : Apart x r) (hX : ∀ i, IsBoundedObservable (X i))
    (hs : ∀ i, DependsOn (X i) (box r : Set Site)) :
    |∫ σ, boxWord x X σ ∂ν.toMeasure| ≤ C * ∏ i, prediction (X i) r := by
  rw [integral_boxWord_wall hν hr hx hX hs]
  simp only [fun i => prediction_wall (hX i).1 r]
  exact abs_integral_le_integral_abs.trans
    (hw _ (fun i => (hX i).gibbsAverage _) (fun i => wall_dependsOn hr (hX i).1 (hs i)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
