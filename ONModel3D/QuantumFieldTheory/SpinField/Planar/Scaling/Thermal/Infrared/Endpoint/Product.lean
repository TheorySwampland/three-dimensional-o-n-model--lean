module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Endpoint.Lattice

/-! Pair the resampled word against an arbitrary bounded exterior observable on the same row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint

open Critical Filter MeasureTheory NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction
open scoped Topology
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open Visible.Endpoint (hole hole_subset Layout Represents centers raw)

variable {r m : ℕ} {x : Fin m → Site} {Y : Stress.Fixed.Observable} {S : Set Site}

private theorem product_update (β : ℝ) (hr : 0 < r)
    (hd : Pairwise fun i j => Disjoint (move (x i) (box r)) (move (x j) (box r)))
    (l : Fin m → Fin 2) (I : Finset (Fin m)) (hY : IsBoundedObservable Y)
    (he : ∀ i ∈ I, ∀ σ η, Y (fillRegion (hole r (x i)) σ η) = Y σ) :
    (∫ σ, (∏ i ∈ I, face β r (x i) (l i) σ) * Y σ ∂(XY.freeState β).toMeasure) =
      ∫ σ, (∏ i ∈ I, (σ (x i)).val (l i)) * Y σ ∂(XY.freeState β).toMeasure := by
  induction I using Finset.induction_on generalizing Y with
  | empty => simp
  | @insert i I hi ih =>
    let H : Stress.Fixed.Observable := fun σ => (∏ j ∈ I, face β r (x j) (l j) σ) * Y σ
    have hH : IsBoundedObservable H := (IsBoundedObservable.of_continuous
      (continuous_finsetProd I (fun j _ => face_continuous β r (x j) (l j)))).mul hY
    have hfix (σ : SpinConfiguration 2) (η : Pattern 2 (hole r (x i))) :
        H (fillRegion (hole r (x i)) σ η) = H σ := by
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j hj => ?_)
        (he i (Finset.mem_insert_self ..) σ η)
      apply face_depends β hr
      intro u hu
      have hn : u ∉ hole r (x i) := fun h =>
        Finset.disjoint_left.mp (hd (show j ≠ i from fun h => hi (h ▸ hj))) hu
          (hole_subset _ _ h)
      exact dite_eq_right hn
    have hraw : IsBoundedObservable (fun σ => (σ (x i)).val (l i) * Y σ) :=
      (coordinate_bounded _ _).mul hY
    have hstep := ih hraw (by
      intro j hj σ η
      have hn : x i ∉ hole r (x j) := fun h =>
        Finset.disjoint_left.mp (hd (show i ≠ j from fun h => hi (h ▸ hj)))
          (Shell.Arm.center _ _) (hole_subset _ _ h)
      rw [he j (Finset.mem_insert_of_mem hj), fillRegion, dite_eq_right hn])
    simp only [Finset.prod_insert hi, mul_assoc]
    refine (face_insert β r (x i) (l i) hH hfix).trans ?_
    change (∫ σ, (σ (x i)).val (l i) * ((∏ j ∈ I, face β r (x j) (l j) σ) * Y σ)
      ∂(XY.freeState β).toMeasure) = _
    refine Eq.trans ?_ (hstep.trans ?_)
    · exact integral_congr_ae (.of_forall fun _ => mul_left_comm _ _ _)
    · exact integral_congr_ae (.of_forall fun _ => mul_left_comm _ _ _)

/-- An untouched exterior reading can be kept while resampling every
letter in the word. -/
theorem replace (β : ℝ) (hr : 0 < r)
    (hd : Pairwise fun i j => Disjoint (move (x i) (box r)) (move (x j) (box r)))
    (hs : ∀ i, (move (x i) (box r) : Set Site) ⊆ S)
    (l : Fin m → Fin 2) (hY : IsBoundedObservable Y) (hy : DependsOn Y Sᶜ) :
    (∫ σ, (∏ i, face β r (x i) (l i) σ) * Y σ ∂(XY.freeState β).toMeasure) =
      ∫ σ, (∏ i, (σ (x i)).val (l i)) * Y σ ∂(XY.freeState β).toMeasure := by
  refine product_update β hr hd l _ hY fun i _ σ η => hy ?_
  intro u hu
  exact dite_eq_right (show u ∉ hole r (x i) from fun h => hu (hs i (hole_subset _ _ h)))

theorem representative {β L : ℝ} (hβ : 0 ≤ β) {y : Config 2 m} {p : ℕ+} (w : Spacing)
    (hg : Layout (centers p y) r S) (l : Fin m → Fin 2)
    (hl : w.val * Dose.arm β (box (r - 1)) 0 ≤ L) :
    ∃ F, Represents (XY.freeState β) S F (raw (fun _ => w) p l y) (L ^ m) := by
  let u := centers p y
  refine ⟨fun σ => w.val ^ m * ∏ i, face β r (u i) (l i) σ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_const.mul (continuous_finsetProd _ fun i _ =>
      face_continuous β r (u i) (l i))
  · intro σ τ he
    exact congrArg (w.val ^ m * ·) (Finset.prod_congr rfl fun i _ =>
      (face_depends β hg.pos (u i) (l i)).mono (hg.support i) he)
  · intro σ
    have hw : 0 < w.val := w.property
    have hf (i) : |w.val * face β r (u i) (l i) σ| ≤ L := by
      rw [abs_mul, abs_of_pos hw]
      exact (mul_le_mul_of_nonneg_left (face_bound hβ _ _ _ _) hw.le).trans hl
    have hprod := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => abs_nonneg (w.val * face β r (u i) (l i) σ)) (fun i _ => hf i)
    simpa only [← Finset.abs_prod, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] using hprod
  · exact .of_continuous (continuous_const.mul (continuous_finsetProd _ fun i _ =>
      (EuclideanSpace.proj (l i)).continuous.comp (continuous_apply (u i)).subtypeVal))
  · intro σ τ he
    exact congrArg (w.val ^ m * ·) (Finset.prod_congr rfl fun i _ =>
      congrArg (fun z : Spin 2 => z.val (l i)) (he _ (hg.support i (Shell.Arm.center _ _))))
  · intro Y hY hy
    simp only [raw, mul_assoc, integral_const_mul]
    exact congrArg (w.val ^ m * ·) (replace β hg.pos hg.separate hg.support l hY hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint
end
