module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Box.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! Replacing separated insertions by their wall predictions in a row. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect

open Stress Stress.Fixed Stress.Fixed.Construction
open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open QFTInfra.Lattice.MaximalCorrelation (translate)

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r : ℕ}
    {x : Fin n → Site} {X : Fin n → Observable} {C : ℝ}

private theorem rest_spectator (hx : Apart x r)
    (hs : ∀ i, DependsOn (X i) (box r : Set Site)) (i : Fin n) :
    DependsOn (fun σ => ∏ j ∈ Finset.univ.erase i,
        X j (QFTInfra.Lattice.MaximalCorrelation.translate (x j) σ))
      {u | u - x i ∉ box (r - 1)} := by
  intro σ τ he
  refine Finset.prod_congr rfl fun j hj => hs j fun u hu => ?_
  exact he (x j + u) fun hm =>
    hx.outside (Finset.mem_erase.mp hj).1.symm hu (Cut.box_subset (by omega) hm)

private theorem rest_bounded (x : Fin n → Site) (hX : ∀ i, IsBoundedObservable (X i)) (i : Fin n) :
    IsBoundedObservable (fun σ => ∏ j ∈ Finset.univ.erase i,
        X j (QFTInfra.Lattice.MaximalCorrelation.translate (x j) σ)) := by
  choose b hb using fun j => (hX j).2
  exact ⟨Finset.measurable_fun_prod _ (fun j _ => ((hX j).translate _).1),
    ∏ j ∈ Finset.univ.erase i, b j, fun σ => by
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => hb j _⟩

private theorem factor_update (x : Fin n → Site) (X : Fin n → Observable) (i : Fin n)
    (Z : Observable) (σ : SpinConfiguration 2) :
    boxWord x (Function.update X i Z) σ =
      Z (QFTInfra.Lattice.MaximalCorrelation.translate (x i) σ) * ∏ j ∈ Finset.univ.erase i,
          X j (QFTInfra.Lattice.MaximalCorrelation.translate (x j) σ) := by
  rw [boxWord, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private theorem update_one (hν : Row β ν) (hx : Apart x r)
    (hX : ∀ i, IsBoundedObservable (X i)) (hs : ∀ i, DependsOn (X i) (box r : Set Site))
    (i : Fin n) :
    (∫ σ, boxWord x (Function.update X i (gibbsAverage β (box (r - 1)) (X i))) σ ∂ν.toMeasure) =
      ∫ σ, boxWord x X σ ∂ν.toMeasure := by
  have h := integral_wall_mul hν (x i) (hX i) (rest_bounded x hX i) (rest_spectator hx hs i)
  simp only [factor_update]
  refine h.symm.trans ?_
  simp only [← factor_update x X i, Function.update_eq_self]

theorem integral_boxWord_wall (hν : Row β ν) (hr : 0 < r)
    (hx : Apart x r) (hX : ∀ i, IsBoundedObservable (X i))
    (hs : ∀ i, DependsOn (X i) (box r : Set Site)) :
    (∫ σ, boxWord x X σ ∂ν.toMeasure) =
      ∫ σ, boxWord x (fun i => gibbsAverage β (box (r - 1)) (X i)) σ ∂ν.toMeasure := by
  let F (s : Finset (Fin n)) (i : Fin n) :=
    if i ∈ s then gibbsAverage β (box (r - 1)) (X i) else X i
  have hb (s : Finset (Fin n)) (i : Fin n) : IsBoundedObservable (F s i) := by
    unfold F
    split
    · exact (bounded_update (hX i)) _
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
          Function.update (F s) i (gibbsAverage β (box (r - 1)) (F s i)) := by
        funext j
        by_cases hij : j = i
        · subst j
          simp [F, hi]
        · simp [F, hij]
      rw [he, update_one hν hx (hb s) (hd s) i, ih]
  simpa [F] using (hall Finset.univ).symm

/-- The signed multi-slot estimate holds for arbitrary bounded Borel
observations on the closed cubes, even when they read the outer layer. -/
theorem WallBound.estimate (hw : WallBound β ν x r C) (hν : Row β ν)
    (hr : 0 < r) (hx : Apart x r) (hX : ∀ i, IsBoundedObservable (X i))
    (hs : ∀ i, DependsOn (X i) (box r : Set Site)) :
    |∫ σ, boxWord x X σ ∂ν.toMeasure| ≤ C * ∏ i, prediction β (X i) r := by
  rw [integral_boxWord_wall hν hr hx hX hs]
  simp only [fun i => prediction_wall (β := β) (hX i).1 r]
  exact abs_integral_le_integral_abs.trans
    (hw _ (fun i => (bounded_update (hX i)) _) (fun i => wall_dependsOn hr (hX i).1 (hs i)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect
end
