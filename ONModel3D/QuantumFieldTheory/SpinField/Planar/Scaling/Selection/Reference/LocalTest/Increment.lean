module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Window

/-! The squared missing-site increment is bounded by a reciprocal posterior increment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Submodule
open scoped Classical RealInnerProductSpace Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {S T : Finset Site} {i : Site}
open Meet.Reading.Orbit (source step constant)

variable {b : ℕ} {K : Channel b A}

variable [Nonempty A] (hk : K.push q = q)

theorem localize_inner (S : Finset Site) (f g : Hilbert q) :
    ⟪(source hk).localize S f,g⟫ = ⟪f,(source hk).localize S g⟫ := by
  have h := (window q S).inner_starProjection_left_eq_right f g
  rwa [window_apply hk,window_apply hk] at h

theorem local_square {f : Hilbert q} (hf : (source hk).localize S f = f) :
    ‖f‖ ^ 2 = ∑ x, entries q S x * (source hk).average S x f ^ 2 := by
  have he := (source hk).norm_expand S (fun x => (source hk).average S x f)
  rw [Sample.localize_apply,Sample.projection] at hf
  rw [hf] at he
  exact he

theorem local_le {f g : Hilbert q} (hf : (source hk).localize S f = f)
    (hg : (source hk).localize S g = g)
    (ha : ∀ x, |(source hk).average S x f| ≤ |(source hk).average S x g|) : ‖f‖ ≤ ‖g‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [local_square hk hf,local_square hk hg]
  exact sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (sq_le_sq.mpr (ha x)) ((source hk).positive S x).le

theorem difference_inner (h : S ⊆ T) (f : Hilbert q) :
    let d := (source hk).localize T f - (source hk).localize S f
    ‖d‖^2 = ⟪f,d⟫ := by
  intro d
  have ht : (source hk).localize T d = d := by
    rw [show d = _ from rfl,map_sub,Sample.localize_large _ (Subset.refl T),
      Sample.localize_large _ h]
  have hs : (source hk).localize S d = 0 := by
    rw [show d = _ from rfl,map_sub,Sample.localize_small _ h,
      Sample.localize_small _ (Subset.refl S),sub_self]
  rw [← real_inner_self_eq_norm_sq]
  change ⟪(source hk).localize T f - (source hk).localize S f,d⟫ = _
  rw [inner_sub_left,localize_inner hk,localize_inner hk,ht,hs,inner_zero_right,sub_zero]

theorem compare_cut (h : S ⊆ T) (hi : i ∈ S) (x : ↥({i} : Finset Site) → A) :
    let Q := source hk
    let f := (Hilbert.tests q).word {i} x
    let g := step hk (reciprocal K q {i} x)
    ‖cut {i} x (Q.localize (T.erase i) f - Q.localize (S.erase i) f)‖ ≤
      ‖Q.localize T g - Q.localize S g‖ := by
  intro Q f g
  refine local_le hk (S := T) ?_ ?_ (compare_atom hk h hi x)
  · rw [cut_localize hk (singleton_subset_iff.mpr (h hi)),map_sub,
      Sample.localize_large _ (erase_subset i T),
      Sample.localize_large _ ((erase_subset i S).trans h)]
    rfl
  rw [map_sub,Sample.localize_large _ (Subset.refl T),Sample.localize_large _ h]

omit [Nonempty A] in
theorem word_le_one (S : Finset Site) (x : ↥S → A) : ‖(Hilbert.tests q).word S x‖ ≤ 1 := by
  rw [← cut_one]
  refine (cut_le _ _ _).trans ?_
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq,one_pow]
  change ⟪mark q MeasurableSet.univ,mark q MeasurableSet.univ⟫ ≤ _
  rw [overlap,Set.univ_inter,MeasureTheory.probReal_univ]

theorem compare_square (h : S ⊆ T) (hi : i ∈ S) (x : ↥({i} : Finset Site) → A) :
    let Q := source hk
    let f := (Hilbert.tests q).word {i} x
    let g := step hk (reciprocal K q {i} x)
    ‖Q.localize (T.erase i) f - Q.localize (S.erase i) f‖^2 ≤
      ‖Q.localize T g - Q.localize S g‖ := by
  intro Q f g
  let d := Q.localize (T.erase i) f - Q.localize (S.erase i) f
  have he : cut {i} x f = f := by
    rw [show f = _ from rfl,cut_word (Subset.refl _)]
    exact ite_eq_left rfl
  refine le_trans ?_ (compare_cut hk h hi x)
  rw [difference_inner hk (erase_subset_erase i h)]
  change ⟪f,d⟫ ≤ ‖cut {i} x d‖
  have ht : ⟪f,cut {i} x d⟫ = ⟪f,d⟫ := by rw [← cut_inner,he]
  rw [← ht]
  exact (real_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (word_le_one _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
