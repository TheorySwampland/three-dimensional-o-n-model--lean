module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Tower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main

/-! # Finite-volume prediction bound for separated local observations -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Infinity

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

section

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Gap.Compact (ApartAt)

variable {m R : ℕ} {x : Fin m → Site} {q : Fin m → ℕ} {X : Fin m → Observable}

private theorem update_mul {Λ : Finset Site} {F H : Observable}
    (hf : IsBoundedObservable F) (hh : IsBoundedObservable H)
    (he : DependsOn H {x | x ∉ Λ}) :
    gibbsAverage Λ (fun τ => F τ * H τ) = fun σ => gibbsAverage Λ F σ * H σ := by
  have hfill (σ : SpinConfiguration 2) (η : Pattern 2 Λ) : H (fillRegion Λ σ η) = H σ :=
    he fun _ hx => dite_eq_right hx
  funext σ
  simp only [gibbsAverage_finite hf.1, gibbsAverage_finite (hf.mul hh).1,
    ← integral_patternLaw, hfill, integral_mul_const]

private theorem update_one (hx : ApartAt x q)
    (hb : ∀ i, IsBoundedObservable (X i))
    (hs : ∀ i, DependsOn (X i) (box (q i) : Set Site)) (i : Fin m) :
    gibbsAverage (move (x i) (box (q i - 1))) (boxWord x X) =
      boxWord x (Function.update X i (gibbsAverage (box (q i - 1)) (X i))) := by
  let H := Transfer.group X x (Finset.univ.erase i)
  have hf (F : Observable) : boxWord x (Function.update X i F) =
      fun σ => (F ∘ shift (x i)) σ * H σ := by
    funext σ
    rw [boxWord, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self]
    refine congrArg ((F ∘ shift (x i)) σ * ·) ?_
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rfl
  have hh : DependsOn H {u | u ∉ move (x i) (box (q i - 1))} := by
    intro σ τ he
    refine Finset.prod_congr rfl fun j hj => hs j fun u hu => he (x j + u) ?_
    intro h
    exact hx.outside (Finset.mem_erase.mp hj).1.symm hu
      ((mem_move (x i) _).mp (by simpa using h))
  have hv := hf (X i)
  rw [Function.update_eq_self] at hv
  have hF : IsBoundedObservable (X i ∘ shift (x i)) := (hb i).translate _
  rw [hv, update_mul hF (Transfer.group_bounded hb x _) hh, hf, gibbsAverage_shift (hb i).1]

/-- Each interior Gibbs update fits inside the large prediction cube.
An updated factor now depends only on its wall and remains outside every
other update region. -/
theorem update_all (hx : ApartAt x q) (hq : ∀ i, 0 < q i)
    (hb : ∀ i, IsBoundedObservable (X i)) (hs : ∀ i, DependsOn (X i) (box (q i) : Set Site))
    (hR : ∀ i, move (x i) (box (q i - 1)) ⊆ box (R - 1)) :
    prediction (boxWord x X) R =
      prediction (boxWord x (fun i => gibbsAverage (box (q i - 1)) (X i))) R := by
  let F (s : Finset (Fin m)) (i : Fin m) :=
    if i ∈ s then gibbsAverage (box (q i - 1)) (X i) else X i
  have hb' (s : Finset (Fin m)) (i : Fin m) : IsBoundedObservable (F s i) := by
    unfold F
    split
    · exact (hb i).gibbsAverage _
    · exact hb i
  have hs' (s : Finset (Fin m)) (i : Fin m) : DependsOn (F s i) (box (q i) : Set Site) := by
    unfold F
    split
    · exact (wall_dependsOn (hq i) (hb i).1 (hs i)).mono
        (Finset.coe_subset.mpr Finset.sdiff_subset)
    · exact hs i
  have hf (s) : IsBoundedObservable (boxWord x (F s)) :=
    Transfer.group_bounded (hb' s) x _
  have hall (s : Finset (Fin m)) :
      prediction (boxWord x (F s)) R = prediction (boxWord x X) R := by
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
      rw [← ih, prediction_wall (hf _).1, prediction_wall (hf s).1, he,
        ← update_one hx (hb' s) (hs' s) i, gibbsAverage_tower (hR i) (hf s)]
  simpa [F] using! (hall Finset.univ).symm

end

section

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Construction.WallGate
open Gap.Compact (ApartAt)

variable {m R : ℕ} {x : Fin m → Site} {q : Fin m → ℕ} {X : Fin m → Observable} {C : ℝ}

theorem finite_wall (hx : ApartAt x q) (hq : ∀ i, 0 < q i)
    (hR : ∀ i, move (x i) (box (4 * q i)) ⊆ box (4 * R))
    (hC : 0 < C)
    (hc : ∀ i, Cost betaChi (box (4 * q i)) (box (q i)) (cubeWall (4 * q i)) C)
    (hb : ∀ i, IsBoundedObservable (X i)) (hs : ∀ i, DependsOn (X i) (cubeWall (q i) : Set Site)) :
    (∫ σ, |boxWord x X σ| ∂(freeCube R).toMeasure) ≤
      C^m * ∏ i, ∫ σ, |X i σ| ∂(freeCube (q i)).toMeasure := by
  have hF : WallGate.Family (box (4*R)) (fun i => move (x i) (box (4 * q i)))
      (fun i => move (x i) (box (q i))) (fun i => move (x i) (cubeWall (4 * q i))) :=
    ⟨hR, hx.disjoint, fun i => Finset.map_subset_map.mpr (Critical.Cut.box_subset (by omega)),
      fun _ => Finset.map_subset_map.mpr Finset.sdiff_subset,
      fun i => (Finset.disjoint_map _).mpr (cube_disjoint (hq i)),
      fun i => Finset.inter_subset_left.trans (moved_inside _ (by have := hq i; omega))⟩
  let Y := fun i σ => X i (shift (x i) σ)
  have hy (i) : IsBoundedObservable (Y i) := (hb i).translate _
  have hl (i) : DependsOn (Y i) (move (x i) (box (q i)) : Set Site) :=
    shift_dependsOn ((hs i).mono (Finset.coe_subset.mpr Finset.sdiff_subset)) _
  have hv := hF.bounded_estimate NonGaussian.Threshold.betaChi_pos.le ⟨0,WallGate.origin_mem _⟩
    (C := fun _ => C) (fun _ => hC) (fun i => (hc i).move_by (x i)) hy hl
  simp only [boxWord, Finset.abs_prod]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hv
  exact hv.trans_eq (congrArg (_ * ·) (Finset.prod_congr rfl fun i _ =>
    shifted_integral (hb i).1.abs (x i) (box (4 * q i))))

/-- Exposing the small walls before taking absolute values avoids any
bound on the ordinary moments of the sources. -/
theorem product_price (hx : ApartAt x q) (hq : ∀ i, 0 < q i) (hp : 0 < R)
    (hR : ∀ i, move (x i) (box (4 * q i)) ⊆ box (R-1))
    (hC : 0 < C)
    (hc : ∀ i, Cost betaChi (box (4 * q i)) (box (q i)) (cubeWall (4 * q i)) C)
    (hb : ∀ i, IsBoundedObservable (X i)) (hs : ∀ i, DependsOn (X i) (box (q i) : Set Site)) :
    prediction (boxWord x X) R ≤ C^m * ∏ i, prediction (X i) (q i) := by
  have hl (i) : move (x i) (box (q i - 1)) ⊆ box (R-1) :=
    (Finset.map_subset_map.mpr (Critical.Cut.box_subset (by omega))).trans (hR i)
  have ht (i) := (hb i).gibbsAverage (box (q i - 1))
  have hu (i) := wall_dependsOn (hq i) (hb i).1 (hs i)
  have hW : IsBoundedObservable (boxWord x (fun i => gibbsAverage (box (q i - 1)) (X i))) :=
    Transfer.group_bounded ht x _
  rw [update_all hx hq hb hs hl]
  refine (prediction_le_integral hp hW.1 (hW.integrable _)).trans ?_
  simp only [fun i => prediction_wall (hb i).1 (q i)]
  exact finite_wall hx hq (fun i => (hR i).trans (Critical.Cut.box_subset (by omega)))
    hC hc ht hu

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Infinity
end
